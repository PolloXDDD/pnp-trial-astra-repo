/-
  Extremal plane. The fourth count at any number of private coordinates
  above the stated dimension is forced to be at least 2^d - 3.
-/
import Forced
set_option autoImplicit false
namespace AffineCount.Fourth

variable {q : Two → Nat}

theorem cycle_tri (x y z : Two) : tri y z x = tri x y z := by
  exact (by simp only [Prod.forall]; decide :
    ∀ x y z : Two, tri y z x = tri x y z) x y z

theorem triswap (x y z : Two) : tri x z y = tri x y z := by
  exact (by simp only [Prod.forall]; decide :
    ∀ x y z : Two, tri x z y = tri x y z) x y z

theorem powpos (n : Nat) : 1 ≤ 2^n := Nat.one_le_two_pow

theorem tailBound (n : Nat) (x y z : Two) (h : Form (n+2) q)
    (hx : q x = 1) (hy : q y = 1) (hz : q z = 2^(n+2)-1) :
    2^(n+2) ≤ q (tri x y z) + 3 := by
  induction n generalizing q with
  | zero =>
    have := lowerBase x y z h hx hy hz
    omega
  | succ j ih =>
    have c := powpos j
    obtain ⟨r,hr,h1,h2,he⟩ := offset (m:=j+1) x y z h
      (by simp only [Nat.pow_succ]; omega) (by simp only [Nat.pow_succ]; omega)
      (by simp only [Strict,Nat.pow_succ] at *; omega)
    rw [if_neg (by simp only [Nat.pow_succ] at *; omega)] at he
    have hrz : r z = 2^(j+2)-1 := by simp only [Nat.pow_succ] at *; omega
    have I := ih hr (h1.trans hx) (h2.trans hy) hrz
    simp only [Nat.pow_succ] at *
    omega

theorem middleBound (n : Nat) (x y z : Two) (h : Form (n+2) q)
    (hx : q x = 1) (hy : q y = 2^(n+1)-1) (hz : q z = 2^(n+1)+1) :
    2^(n+2) ≤ q (tri x y z) + 3 := by
  cases n with
  | zero =>
    have := lowerBase x y z h hx hy hz
    omega
  | succ j =>
    have c := powpos j
    obtain ⟨r,hr,h1,h2,he⟩ := offset (m:=j+1) x y z h
      (by simp only [Nat.pow_succ]; omega) (by omega)
      (by simp only [Strict,Nat.pow_succ] at *; omega)
    rw [if_neg (by omega)] at he
    have I := tailBound j x z y hr (h1.trans hx) (by omega) (h2.trans hy)
    rw [triswap] at I
    simp only [Nat.pow_succ] at *
    omega

theorem criticalBound (n : Nat) (h : Form (n+3) q)
    (hx : q ff = 2^(n+1)-1) (hy : q ft = 2^(n+1)+1)
    (hz : q tf = 2^(n+2)+1) : 2^(n+3) ≤ q tt + 3 := by
  have c := powpos n
  obtain ⟨r,hr,h1,h2,he⟩ := offset (m:=n+1) ff ft tf h
    (by simp only [Nat.pow_succ] at *; omega)
    (by simp only [Nat.pow_succ] at *; omega)
    (by simp only [Strict,Nat.pow_succ] at *; omega)
  rw [if_neg (by simp only [Nat.pow_succ] at *; omega)] at he
  change q tf = 2^(n+2) + r tf ∧ q tt = 2^(n+2) + r tt at he
  have I := middleBound n tf ff ft hr (by omega) (h1.trans hx) (h2.trans hy)
  change 2^(n+2) ≤ r tt + 3 at I
  simp only [Nat.pow_succ] at *
  omega

theorem criticalAny (n m : Nat) (dim : n+3 ≤ m) (h : Form m q)
    (hx : q ff = 2^(n+1)-1) (hy : q ft = 2^(n+1)+1)
    (hz : q tf = 2^(n+2)+1) : 2^(n+3) ≤ q tt + 3 := by
  induction dim generalizing q with
  | refl => exact criticalBound n h hx hy hz
  | @step m hm ih =>
    have bound : n+3 ≤ m := hm
    cases m with
    | zero => omega
    | succ j =>
      have c := powpos n
      have b : 2^(n+2) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨r,hr,h1,h2,he⟩ := offset (m:=j) ff ft tf h
        (by simp only [Nat.pow_succ] at *; omega)
        (by simp only [Nat.pow_succ] at *; omega)
        (by simp only [Strict,Nat.pow_succ] at *; omega)
      rw [if_pos (by simp only [Nat.pow_succ] at *; omega)] at he
      change q tf = r tf ∧ q tt = r tt at he
      rw [he.2]
      exact ih hr (h1.trans hx) (h2.trans hy) (he.1.symm.trans hz)

theorem machine_corner_bound (n m : Nat) (dim : n+3 ≤ m)
    (f : Two × V m → Bool) (h : Computable2 f)
    (hx : count m f ff = 2^(n+1)-1) (hy : count m f ft = 2^(n+1)+1)
    (hz : count m f tf = 2^(n+2)+1) : 2^(n+3) ≤ count m f tt + 3 :=
  criticalAny n m dim ((form_iff_machine m _).mpr ⟨f,h,rfl⟩) hx hy hz

#print axioms AffineCount.Fourth.machine_corner_bound
end AffineCount.Fourth
