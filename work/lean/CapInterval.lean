/-
  The universal cap boundary for genuine affine-query width-two machines.
  No premise about the length, the order of the queries or unambiguity.
-/
import PlaneFit
set_option autoImplicit false
namespace AffineCount.Fourth

def EveryTriple (m k : Nat) : Prop :=
  ∀ a b c : Nat, a ≤ k → b ≤ k → c ≤ k →
    ∃ f : Two × V m → Bool, Computable2 f ∧ count m f ff = a ∧
      count m f ft = b ∧ count m f tf = c ∧ ∀ x, count m f x ≤ k

theorem sufficient {d m k L : Nat} (dim : d ≤ m) (upperK : k ≤ 2^d)
    (cap : L ≤ k) (construct : Total d L) : EveryTriple m k := by
  intro a b c ha hb hc
  have result := construct a b c (Nat.le_trans ha upperK) (Nat.le_trans hb upperK)
    (Nat.le_trans hc upperK)
  obtain ⟨f,hf,e1,e2,e3,e4⟩ := ((result.more dim).mono cap).machine
  refine ⟨f,hf,e1,e2,e3,?_⟩
  rintro ⟨x,y⟩
  cases x <;> cases y
  · exact e1.symm ▸ ha
  · exact e2.symm ▸ hb
  · exact e3.symm ▸ hc
  · exact e4

theorem optimal_corner (n m : Nat) (dim : n+3 ≤ m) :
    ∃ f : Two × V m → Bool, Computable2 f ∧
      count m f ff = 2^(n+1)-1 ∧ count m f ft = 2^(n+1)+1 ∧
      count m f tf = 2^(n+2)+1 ∧ count m f tt = 2^(n+3)-3 := by
  have h := powpos n
  have t := upper (n+1) (2^(n+1)-1) (2^(n+1)+1) (2^(n+2)+1)
    (by simp only [Nat.pow_succ]; omega)
    (by simp only [Nat.pow_succ]; omega)
    (by simp only [Nat.pow_succ]; omega)
  obtain ⟨f,hf,e1,e2,e3,e4⟩ := (t.more dim).machine
  have lb := machine_corner_bound n m dim f hf e1 e2 e3
  refine ⟨f,hf,e1,e2,e3,?_⟩
  simp only [Nat.pow_succ] at *
  omega

theorem cap_interval (d m k : Nat) (dim : d ≤ m) (lowerK : 2^d < 2*k)
    (upperK : k ≤ 2^d) : EveryTriple m k ↔ 2^d ≤ k+3 := by
  constructor
  · intro H
    cases d with
    | zero => omega
    | succ d =>
      cases d with
      | zero => omega
      | succ d =>
        cases d with
        | zero => omega
        | succ n =>
          have c := powpos n
          have low : 2^(n+2)+1 ≤ k := by simp only [Nat.pow_succ] at *; omega
          obtain ⟨f,hf,e1,e2,e3,e4⟩ :=
            H (2^(n+1)-1) (2^(n+1)+1) (2^(n+2)+1)
              (by simp only [Nat.pow_succ] at *; omega)
              (by simp only [Nat.pow_succ] at *; omega) low
          have lb := machine_corner_bound n m dim f hf e1 e2 e3
          have q := e4 tt
          exact Nat.le_trans lb (Nat.add_le_add_right q 3)
  · intro h
    cases d with
    | zero => exact sufficient dim upperK (Nat.zero_le _) base0
    | succ d =>
      cases d with
      | zero => exact sufficient dim upperK (Nat.zero_le _) base1
      | succ n => exact sufficient dim upperK (by simp only [Nat.pow_succ] at *; omega) (upper n)

#print axioms AffineCount.Fourth.optimal_corner
#print axioms AffineCount.Fourth.cap_interval
end AffineCount.Fourth
