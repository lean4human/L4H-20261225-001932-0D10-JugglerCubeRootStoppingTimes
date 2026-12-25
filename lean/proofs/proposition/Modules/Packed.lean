import Batch
namespace Juggler

def bits (w : ℕ) := 16*(1+(w%2048))
def digit (w : ℕ) := (w >>> 11) % (1 <<< bits w)
def tail (w : ℕ) := w >>> (11 + bits w)

def test : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k+1, n, x, w =>
    if 0 < x ∧ (x < n ∨ (x%2=0 ∧ x < n^3)) then w
    else
      let y := digit w
      let a := if x%2=0 then x else x^4
      if y^3 ≤ a ∧ a < (y+1)^3 then test k n y (tail w) else 0

theorem tested (k n x w : ℕ) (h : test k n x w ≠ 0)
    (ih : ∀ y, 0 < y → y < n → Hits y) : Hits x := by
  induction k generalizing x w with
  | zero => exact False.elim (h rfl)
  | succ k ind =>
    rw [test] at h
    split at h
    · rename_i hx
      rcases hx with ⟨p,l|⟨e,l⟩⟩
      · exact ih x p l
      · exact even p e l ih
    · dsimp only at h
      have hy : oeis383135_step x (digit w) := by
        by_contra bad
        exact h (ite_eq_right bad)
      rw [ite_eq_left (show (digit w)^3 ≤ (if x%2=0 then x else x^4) ∧
        (if x%2=0 then x else x^4) < (digit w+1)^3 from hy)] at h
      exact advance hy (ind _ _ h)

def verify : ℕ → ℕ → ℕ → Bool
  | 0, _, w => w == 1
  | k+1, i, w =>
    let u := test 64 (2*i+1) (2*i+1) w
    !(u == 0) && verify k (i+1) u

theorem verified (k i w : ℕ) (h : verify k i w = true) : Range i (i+k) := by
  induction k generalizing i w with
  | zero => intro j a b; omega
  | succ k ind =>
    simp only [verify,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at h
    intro j a b
    by_cases e : j=i
    · subst j; exact tested _ _ _ _ h.1
    exact ind _ _ h.2 j (by omega) (by omega)

end Juggler
