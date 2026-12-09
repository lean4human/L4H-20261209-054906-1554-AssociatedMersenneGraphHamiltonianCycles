-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S1.Words.AssociatedMersenne.SingleRunDegrees


open D5.S1.Words.AssociatedMersenne
open D5.S1.Words.AssociatedMersenne.CircularWords
open D5.S1.Words.AssociatedMersenne.RunTupleBijection
open D5.S1.Words.AssociatedMersenne.SingleRunDegrees

private theorem admissible_iff {n : ℕ} (w : Fin n → Bool) :
    mersenneAdmissible w ↔ Admissible w := by
  change (_ ∧ ∀ i r, mersenneRunStart w i r → _) ↔
    (_ ∧ ∀ i r, IsOneRunStart w i r → _)
  simp only [mersenneRunStart, IsOneRunStart, show @mersenneOffset = @cycAdd from rfl,
    cycAdd_sub_one]

private theorem adjacent_symm {n : ℕ} {v w : mersenneVertex n}
    (h : mersenneAdjacent v w) : mersenneAdjacent w v := by
  obtain ⟨i, hi, he⟩ := h
  exact ⟨i, hi.symm, fun j hj => (he j hj).symm⟩

private theorem adjacent_flip {n : ℕ} {v w : mersenneVertex n}
    (h : mersenneAdjacent v w) :
    ∃ i : Fin n, Admissible (CircularWords.flip v.val i) ∧ CircularWords.flip v.val i = w.val := by
  obtain ⟨i, hi, he⟩ := h
  have heq : CircularWords.flip v.val i = w.val := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa [CircularWords.flip] using
        (show (!v.val i) = w.val i by cases hv : v.val i <;> cases hw : w.val i <;> simp_all)
    · simpa [CircularWords.flip, Function.update_of_ne hj] using he j hj
  exact ⟨i, heq ▸ (admissible_iff w.val).mp w.property, heq⟩

private theorem previous_ne_next {m : ℕ} (i : Fin (m + 3)) : i - 1 ≠ i + 1 := by
  intro he
  have h := congrArg (fun j : Fin (m + 3) => j + 1) he
  rw [sub_add_cancel, add_assoc] at h
  have htwo : (1 : Fin (m + 3)) + 1 = Fin.ofNat (m + 3) 2 := rfl
  rw [htwo] at h
  have hzero : (0 : Fin (m + 3)) = Fin.ofNat (m + 3) 2 :=
    add_left_cancel ((add_zero i).trans h)
  have hval := congrArg Fin.val hzero
  change 0 = 2 % (m + 3) at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

private theorem cycle_neighbors {n m : ℕ} (order : Fin (m + 3) ≃ mersenneVertex n)
    (edges : ∀ i, mersenneAdjacent (order i) (order (i + 1))) (i : Fin (m + 3)) :
    mersenneAdjacent (order i) (order (i - 1)) ∧
      mersenneAdjacent (order i) (order (i + 1)) ∧ order (i - 1) ≠ order (i + 1) := by
  refine ⟨adjacent_symm ?_, edges i, fun h => previous_ne_next i (order.injective h)⟩
  simpa only [sub_add_cancel] using edges (i - 1)

private theorem degree_at_least_two {n : ℕ} {v x y : mersenneVertex n}
    (hx : mersenneAdjacent v x) (hy : mersenneAdjacent v y) (hne : x ≠ y) :
    2 ≤ degree v.val := by
  classical
  obtain ⟨i, hi, hxi⟩ := adjacent_flip hx
  obtain ⟨j, hj, hyj⟩ := adjacent_flip hy
  have hij : i ≠ j := by
    rintro rfl
    exact hne (Subtype.ext (hxi.symm.trans hyj))
  have hsubset : {i, j} ⊆ Finset.univ.filter (fun k => Admissible (CircularWords.flip v.val k)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [hi]
    · simp [hj]
  simpa [degree, hij] using Finset.card_le_card hsubset

private theorem degree_two_neighbors {n : ℕ} {v x y z : mersenneVertex n}
    (hd : degree v.val = 2) (hx : mersenneAdjacent v x) (hy : mersenneAdjacent v y)
    (hne : x ≠ y) (hz : mersenneAdjacent v z) : z = x ∨ z = y := by
  classical
  obtain ⟨i, hi, hxi⟩ := adjacent_flip hx
  obtain ⟨j, hj, hyj⟩ := adjacent_flip hy
  obtain ⟨k, hk, hzk⟩ := adjacent_flip hz
  have hij : i ≠ j := by
    rintro rfl
    exact hne (Subtype.ext (hxi.symm.trans hyj))
  have hsubset : {i, j} ⊆ Finset.univ.filter (fun a => Admissible (CircularWords.flip v.val a)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp [hi]
    · simp [hj]
  have hd' : (Finset.univ.filter (fun a => Admissible (CircularWords.flip v.val a))).card = 2 :=
    hd
  have he := Finset.eq_of_subset_of_card_le hsubset (by simp [hd', hij])
  have hmem : k ∈ ({i, j} : Finset (Fin n)) := by rw [he]; simp [hk]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact Or.inl (Subtype.ext (hzk.symm.trans hxi))
  · exact Or.inr (Subtype.ext (hzk.symm.trans hyj))

private theorem order_closed {m : ℕ} {V : Type} (order : Fin (m + 3) ≃ V)
    (S : V → Prop) (closed : ∀ i, S (order i) → S (order (i + 1)))
    {v : V} (hv : S v) : ∀ w, S w := by
  have hstep (k : ℕ) :
      S (order (order.symm v + Fin.ofNat (m + 3) k)) := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have he : Fin.ofNat (m + 3) (k + 1) = Fin.ofNat (m + 3) k + 1 := by
        apply Fin.ext
        change (k + 1) % (m + 3) = (k % (m + 3) + 1) % (m + 3)
        exact (Nat.mod_add_mod _ _ _).symm
      rw [he, ← add_assoc]
      exact closed _ ih
  intro w
  let j := order.symm w - order.symm v
  have hj : Fin.ofNat (m + 3) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa [hj, j, add_comm (order.symm v), sub_add_cancel] using hstep j.val

private theorem run_admissible {n r : ℕ} (hr : 0 < r) (h : 2 * r < n) :
    Admissible (singleRun n r) := by
  let i : Fin n := ⟨0, by omega⟩
  have hraw : linearize (singleRun n r) i = rawWord [(r, n - r)] := by
    apply List.ext_getElem
    · simp [linearize, rawWord]
      omega
    · intro k hk hk'
      have hkn : k < n := by simpa [linearize] using hk
      by_cases hkr : k < r
      · simp [i, linearize, singleRun, cycAdd_val, rawWord, Nat.mod_eq_of_lt hkn, hkr]
      · simp [i, linearize, singleRun, cycAdd_val, rawWord, List.getElem_append,
          Nat.mod_eq_of_lt hkn, hkr]
  rw [raw_encoding_admissible_iff _ i _ (by simp) (by simp; omega) hraw]
  simp
  omega

private def blockWord {n : ℕ} [NeZero n] (i : Fin n) (r : ℕ) : Fin n → Bool :=
  fun j => singleRun n r (j - i)

private theorem rotate_block {n : ℕ} [NeZero n] (i : Fin n) (r : ℕ) :
    rotateWord (blockWord i r) i = singleRun n r := by
  funext j
  have he : cycAdd i j.val = i + j := rfl
  simp [rotateWord, blockWord, he, add_sub_cancel_left]

private def blockVertex {n : ℕ} [NeZero n] (i : Fin n) (r : ℕ)
    (hr : 0 < r) (h : 2 * r < n) : mersenneVertex n :=
  ⟨blockWord i r, (admissible_iff _).mpr
    ((rotateWord_admissible_iff _ i).mp (rotate_block i r ▸ run_admissible hr h))⟩

private theorem block_degree {n r : ℕ} [NeZero n] (i : Fin n)
    (hr : 0 < r) (h : 2 * r < n) (hs : n ≤ 2 * r + 2) :
    degree (blockVertex i r hr h).val = min r 2 := by
  change degree (blockWord i r) = min r 2
  rw [← rotateWord_degree _ i, rotate_block]
  have hn : n = 2 * r + 1 + (n - (2 * r + 1)) := by omega
  generalize hq : n - (2 * r + 1) = s at hn
  have hsl : ¬ 2 ≤ s := by omega
  rw [hn, singleRun_degree r s hr, ite_eq_right hsl, Nat.add_zero]

private theorem prev_val {n : ℕ} [NeZero n] (j : Fin n) :
    (j - (Fin.ofNat n 1)).val = if j = 0 then n - 1 else j.val - 1 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact Fin.coe_sub_one j

private theorem block_delete_last {n r : ℕ} [NeZero n] (i : Fin n)
    (hr : 1 < r) (h : 2 * r < n) :
    mersenneAdjacent (blockVertex i r (by omega) h)
      (blockVertex i (r - 1) (by omega) (by omega)) := by
  let last : Fin n := ⟨r - 1, by omega⟩
  refine ⟨i + last, ?_, ?_⟩
  · simp [blockVertex, blockWord, singleRun, add_sub_cancel_left, last, show r - 1 < r by omega]
  · intro j hj
    have hne : (j - i).val ≠ r - 1 := by
      intro he
      have hl : j - i = last := Fin.ext he
      exact hj (by simpa [add_comm] using (sub_eq_iff_eq_add.mp hl))
    have he : (j - i).val < r ↔ (j - i).val < r - 1 := by omega
    change decide ((j - i).val < r) = decide ((j - i).val < r - 1)
    simp only [he]

private theorem block_delete_first {n r : ℕ} [NeZero n] (i : Fin n)
    (hr : 1 < r) (h : 2 * r < n) :
    mersenneAdjacent (blockVertex i r (by omega) h)
      (blockVertex (i + Fin.ofNat n 1) (r - 1) (by omega) (by omega)) := by
  refine ⟨i, ?_, ?_⟩
  · change decide ((i - i).val < r) ≠ decide ((i - (i + Fin.ofNat n 1)).val < r - 1)
    rw [sub_add_eq_sub_sub, prev_val, sub_self, ite_eq_left rfl]
    simp [show 0 < r by omega, show ¬ n - 1 < r - 1 by omega]
  · intro j hj
    have hne : j - i ≠ 0 := sub_ne_zero.mpr hj
    have hvpos : 0 < (j - i).val := Nat.pos_of_ne_zero (fun he => hne (Fin.ext he))
    have he : (j - i).val < r ↔ (j - i).val - 1 < r - 1 := by omega
    change decide ((j - i).val < r) = decide ((j - (i + Fin.ofNat n 1)).val < r - 1)
    rw [sub_add_eq_sub_sub, prev_val, ite_eq_right hne]
    simp only [he]

private theorem block_ne_next {n r : ℕ} [NeZero n] (i : Fin n)
    (hr : 0 < r) (h : 2 * r < n) :
    blockVertex i r hr h ≠ blockVertex (i + Fin.ofNat n 1) r hr h := by
  intro he
  have hb := congrArg (fun v : mersenneVertex n => v.val i) he
  change decide ((i - i).val < r) = decide ((i - (i + Fin.ofNat n 1)).val < r) at hb
  rw [sub_add_eq_sub_sub, prev_val, sub_self, ite_eq_left rfl] at hb
  simp [hr, show ¬ n - 1 < r by omega] at hb

private def cycleLinked {m : ℕ} {V : Type} (order : Fin (m + 3) ≃ V) (v w : V) : Prop :=
  order (order.symm v - 1) = w ∨ order (order.symm v + 1) = w

private theorem cycle_link_symm {m : ℕ} {V : Type} {order : Fin (m + 3) ≃ V} {v w : V}
    (h : cycleLinked order v w) : cycleLinked order w v := by
  rcases h with h | h
  · right
    rw [← h, order.symm_apply_apply, sub_add_cancel, order.apply_symm_apply]
  · left
    rw [← h, order.symm_apply_apply, add_sub_cancel_right, order.apply_symm_apply]

/-- If both graph neighbors of a degree-two vertex occur in the graph, a spanning cycle
must use both incident edges at that vertex. -/
private theorem cycle_forces_links {n m : ℕ} {order : Fin (m + 3) ≃ mersenneVertex n}
    (edges : ∀ i, mersenneAdjacent (order i) (order (i + 1))) {v x y : mersenneVertex n}
    (hd : degree v.val = 2) (hx : mersenneAdjacent v x) (hy : mersenneAdjacent v y)
    (hne : x ≠ y) : cycleLinked order v x ∧ cycleLinked order v y := by
  obtain ⟨hp, hq, hpq⟩ := cycle_neighbors order edges (order.symm v)
  rw [order.apply_symm_apply] at hp hq
  have hprev := degree_two_neighbors hd hx hy hne hp
  have hnext := degree_two_neighbors hd hx hy hne hq
  unfold cycleLinked
  grind

private def zeroVertex (n : ℕ) : mersenneVertex n :=
  ⟨fun _ => false, (admissible_iff _).mpr (zero_admissible n)⟩

private theorem block_ne_zero {n r : ℕ} [NeZero n] (i : Fin n)
    (hr : 0 < r) (h : 2 * r < n) : blockVertex i r hr h ≠ zeroVertex n := by
  intro he
  have hb := congrArg (fun v : mersenneVertex n => v.val i) he
  simp [blockVertex, blockWord, singleRun, zeroVertex, hr] at hb

private theorem no_cycle_small {n : ℕ} (hn : n < 5) : ¬ mersenneHasHamiltonianCycle n := by
  rintro ⟨m, order, edges⟩
  have hdegree (v : mersenneVertex n) : 2 ≤ degree v.val := by
    obtain ⟨hp, hq, hne⟩ := cycle_neighbors order edges (order.symm v)
    rw [order.apply_symm_apply] at hp hq
    exact degree_at_least_two hp hq hne
  by_cases hs : n ≤ 2
  · have hd := hdegree (zeroVertex n)
    change 2 ≤ degree (fun _ : Fin n => false) at hd
    simp [zero_degree, hs] at hd
  · have : NeZero n := ⟨by omega⟩
    have hd := hdegree (blockVertex (0 : Fin n) 1 Nat.one_pos (by omega))
    rw [block_degree _ Nat.one_pos (by omega) (by omega)] at hd
    omega

private theorem no_cycle_large {n : ℕ} (hn : 5 ≤ n) : ¬ mersenneHasHamiltonianCycle n := by
  rintro ⟨m, order, edges⟩
  have : NeZero n := ⟨by omega⟩
  let r := (n - 1) / 2
  have hr : 1 < r := by omega
  have hnr : 2 * r < n := by omega
  have htop : n ≤ 2 * r + 2 := by omega
  let step := Fin.ofNat n 1
  let A (i : Fin n) := blockVertex i r (by omega) hnr
  let B (i : Fin n) := blockVertex i (r - 1) (by omega) (by omega)
  -- The two edges at every longest block are forced.
  have forced (i : Fin n) :
      cycleLinked order (A i) (B i) ∧ cycleLinked order (A i) (B (i + step)) := by
    apply cycle_forces_links edges
    · exact (block_degree i (by omega) hnr htop).trans (min_eq_right (by omega))
    · exact block_delete_last i hr hnr
    · exact block_delete_first i hr hnr
    · exact block_ne_next i (by omega) (by omega)
  let S (v : mersenneVertex n) := (∃ i, v = A i) ∨ ∃ i, v = B i
  have closed (k : Fin (m + 3)) (hk : S (order k)) : S (order (k + 1)) := by
    rcases hk with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hq : mersenneAdjacent (A i) (order (k + 1)) := hi ▸ edges k
      have hd := (block_degree i (by omega) hnr htop).trans (min_eq_right (by omega))
      rcases degree_two_neighbors hd (block_delete_last i hr hnr)
          (block_delete_first i hr hnr) (block_ne_next i (by omega) (by omega)) hq with h | h
      · exact Or.inr ⟨i, h⟩
      · exact Or.inr ⟨i + step, h⟩
    · have hfirst := cycle_link_symm (forced i).1
      have hlast := (forced (i - step)).2
      rw [sub_add_cancel] at hlast
      have hsecond := cycle_link_symm hlast
      have hne : A (i - step) ≠ A i := by
        have h := block_ne_next (i - step) (by omega : 0 < r) hnr
        exact (show A (i - step) ≠ A (i - step + step) from h).trans_eq
          (congrArg A (sub_add_cancel i step))
      rw [← hi] at hfirst hsecond
      simp only [cycleLinked, order.symm_apply_apply] at hfirst hsecond
      left
      rcases hfirst with hfirst | hfirst
      · rcases hsecond with hsecond | hsecond
        · exact (hne (hsecond.symm.trans hfirst)).elim
        · exact ⟨i - step, hsecond⟩
      · exact ⟨i, hfirst⟩
  have hz := order_closed order S closed (v := A 0) (Or.inl ⟨0, rfl⟩) (zeroVertex n)
  rcases hz with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact block_ne_zero i (by omega) hnr hi.symm
  · exact block_ne_zero i (by omega : 0 < r - 1) (by omega) hi.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  by_cases hn : n < 5
  · exact no_cycle_small hn
  · exact no_cycle_large (by omega)
