import Mathlib.Algebra.Group.Fin.Basic

/-- Move a given number of positions forward in the labelled circular word. -/
def mersenneOffset {n : ℕ} (i : Fin n) (j : ℕ) : Fin n :=
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  Fin.ofNat n (i.val + j)

/-- The start of a block of ones, with a zero on each side. -/
def mersenneRunStart {n : ℕ} (w : Fin n → Bool) (i : Fin n) (r : ℕ) : Prop :=
  w (mersenneOffset i (n - 1)) = false ∧
    (∀ j < r, w (mersenneOffset i j) = true) ∧
    w (mersenneOffset i r) = false

/-- Each block of ones of length r is followed by at least r + 1 zeros. -/
def mersenneAdmissible {n : ℕ} (w : Fin n → Bool) : Prop :=
  (n = 0 ∨ ∃ i, w i = false) ∧
    ∀ i r, mersenneRunStart w i r →
      ∀ j ≤ r, w (mersenneOffset (mersenneOffset i r) j) = false

def mersenneVertex (n : ℕ) := {w : Fin n → Bool // mersenneAdmissible w}

/-- Edges of the associated Mersenne graph change exactly one bit. -/
def mersenneAdjacent {n : ℕ} (u v : mersenneVertex n) : Prop :=
  ∃ i, u.val i ≠ v.val i ∧ ∀ j, j ≠ i → u.val j = v.val j

/-- A spanning simple cycle is a cyclic ordering of all vertices of length at least three. -/
def mersenneHasHamiltonianCycle (n : ℕ) : Prop :=
  ∃ m : ℕ, ∃ order : Fin (m + 3) ≃ mersenneVertex n,
    ∀ i, mersenneAdjacent (order i) (order (i + 1))

/-- Wei and Yang, Question 6.1 (cycle part). The set of dimensions is empty. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ¬ mersenneHasHamiltonianCycle n
