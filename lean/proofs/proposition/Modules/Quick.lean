import Batch
namespace Juggler.Quick
def improve (a x : Nat) : Nat := (2*x+a/(x*x))/3

def rankStep (a b d : Nat) : Nat :=
  b + d * (1 - (1 <<< (b+d) - a))

def rank (a : Nat) : Nat :=
  let b := if a < 1 <<< 128 then 0 else
    let u := rankStep a 0 32768
    let u := rankStep a u 16384
    let u := rankStep a u 8192
    let u := rankStep a u 4096
    let u := rankStep a u 2048
    let u := rankStep a u 1024
    let u := rankStep a u 512
    let u := rankStep a u 256
    let u := rankStep a u 128
    u
  let b := rankStep a b 64
  let b := rankStep a b 32
  let b := rankStep a b 16
  let b := rankStep a b 8
  let b := rankStep a b 4
  let b := rankStep a b 2
  let b := rankStep a b 1
  b

def root : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, a =>
    let b := rank a
    if b < 108 then
      let x := 1 <<< (b/3+1)
      let y := improve a (improve a (improve a (improve a (improve a (improve a x)))))
      y - (1 - (1 - (y*y*y - a)))
    else
      let r := (b-12)/6
      let x := (root k (a >>> (3*r)) + 1) <<< r
      let y := improve a x
      y - (1 - (1 - (y*y*y - a)))

def stepTest : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, n, x =>
    if 0 < x ∧ (x < n ∨ (x%2=0 ∧ x < n^3)) then true
    else
      let a := if x%2=0 then x else x^4
      let y := root 16 a
      (y^3-a + (a+1-(y+1)^3) == 0) && stepTest k n y

theorem stepTested (k n x : ℕ) (h : stepTest k n x = true)
    (ih : ∀ y, 0 < y → y < n → Hits y) : Hits x := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ind =>
    rw [stepTest] at h
    split at h
    · rename_i hx
      rcases hx with ⟨p,l|⟨e,l⟩⟩
      · exact ih x p l
      · exact even p e l ih
    · simp only [Bool.and_eq_true,beq_iff_eq,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le] at h
      exact advance ⟨h.1.1,h.1.2⟩ (ind _ h.2)

def checkAuto : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i => stepTest 64 (2*i+1) (2*i+1) && checkAuto k (i+1)

theorem auto (k i : ℕ) (h : checkAuto k i = true) : Range i (i+k) := by
  induction k generalizing i with
  | zero => intro j a b; omega
  | succ k ind =>
    simp only [checkAuto,Bool.and_eq_true] at h
    intro j a b
    by_cases e : j=i
    · subst j; exact stepTested _ _ _ h.1
    exact ind _ h.2 j (by omega) (by omega)

end Juggler.Quick
