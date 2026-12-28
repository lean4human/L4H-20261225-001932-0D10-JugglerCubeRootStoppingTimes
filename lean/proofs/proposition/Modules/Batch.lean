import Descent

namespace Juggler

def run (i : ℕ) : List (List ℕ) → Bool
  | [] => true
  | ys::rest => check (2*i+1) (2*i+1) ys && run (i+1) rest

def Range (i j : ℕ) := ∀ k, i ≤ k → k < j → Good (2*k+1)

theorem append {i j k : ℕ} (a : Range i j) (b : Range j k) : Range i k := by
  intro l hl hu
  by_cases h : l < j
  · exact a l hl h
  · exact b l (by omega) hu

theorem batch (i j : ℕ) (xs : List (List ℕ)) (len : i + xs.length = j)
    (h : run i xs = true) : Range i j := by
  induction xs generalizing i with
  | nil => simp only [List.length_nil] at len; intro k l u; omega
  | cons a xs ind =>
    simp only [run,Bool.and_eq_true] at h
    simp only [List.length_cons] at len
    intro k l u
    by_cases e : k=i
    · subst k; intro ih; exact sound ih a _ h.1
    exact ind (i+1) (by omega) h.2 k (by omega) u

end Juggler
