import Target
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

namespace Juggler

def Hits (x : ℕ) := ∃ k, oeis383135_hits x k

theorem advance {x y : ℕ} (h : oeis383135_step x y) (hy : Hits y) : Hits x := by
  obtain ⟨k,hk⟩ := hy
  exact ⟨k+1,y,h,hk⟩

theorem even {x n : ℕ} (pos : 0 < x) (par : x%2=0) (lt : x < n^3)
    (ih : ∀ y, 0 < y → y < n → Hits y) : Hits x := by
  let P := fun k : ℕ => x < (k+1)^3
  have ex : ∃ k, P k := ⟨n,lt.trans_le (Nat.pow_le_pow_left (by omega) 3)⟩
  let k := Nat.find ex
  have up : x < (k+1)^3 := Nat.find_spec ex
  have low : k^3 ≤ x := by
    by_cases h : k = 0
    · simp [h]
    by_contra! f
    have q : P (k-1) := by unfold P; rw [Nat.sub_add_cancel (by omega)]; exact f
    have r : k ≤ k-1 := Nat.find_min' ex q
    omega
  have kp : 0 < k := by
    by_contra! e
    have : k=0 := by omega
    simp [this] at up
    omega
  have kn : k < n := by
    by_contra! ge
    exact (Nat.not_lt_of_le (Nat.pow_le_pow_left ge 3)) (low.trans_lt lt)
  exact advance (y:=k) (by simpa [oeis383135_step,par] using And.intro low up) (ih k kp kn)

def Good (n : ℕ) := (∀ y, 0 < y → y < n → Hits y) → Hits n

def check (n x : ℕ) : List ℕ → Bool
  | [] => decide (0 < x) && (decide (x < n) || (x%2 == 0 && decide (x < n^3)))
  | y::ys =>
    let a := if x%2=0 then x else x^4
    decide (y^3 ≤ a) && decide (a < (y+1)^3) && check n y ys

theorem sound {n : ℕ} (ih : ∀ y, 0 < y → y < n → Hits y)
    (ys : List ℕ) (x : ℕ) (h : check n x ys = true) : Hits x := by
  induction ys generalizing x with
  | nil =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with ⟨p,l|⟨e,l⟩⟩
    · exact ih x p l
    · exact even p e l ih
  | cons y ys ind =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact advance (y:=y) h.1 (ind y h.2)

theorem close (h : ∀ i : ℕ, 1 ≤ i → i ≤ 3946240 → Good (2*i+1)) :
    ∀ x : Nat, 1 ≤ x → x ≤ 7892481 → ∃ k : Nat, oeis383135_hits x k := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro p b
    have recH : ∀ y, 0 < y → y < x → Hits y := fun y hp hl => ih y hl hp (by omega)
    by_cases one : x=1
    · exact ⟨0,one⟩
    by_cases e : x%2=0
    · have l : x < x^3 := by
        have h1 : 2 ≤ x := by omega
        have h2 := Nat.mul_le_mul_left x h1
        rw [pow_succ, sq]
        nlinarith
      exact even p e l recH
    have d := h (x/2) (by omega) (by omega)
    rw [show 2*(x/2)+1=x by omega] at d
    exact d recH

end Juggler
