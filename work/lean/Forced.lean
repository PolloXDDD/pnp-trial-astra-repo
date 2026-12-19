/-
  Forced private offsets on an affine plane. A public exit cannot
  affect the fourth count alone if it misses the first three.
-/
import Realization
set_option autoImplicit false
namespace AffineCount
namespace Fourth

variable {X : Type} [Space X] {m : Nat} {q : X → Nat}

def Strict (m n : Nat) : Prop :=
  0 < n ∧ n < 2^m ∧ 2*n ≠ 2^m

theorem leaf_out (h : Leaf m q) (x : X) : ¬ Strict m (q x) := by
  cases h with
  | @endpoint d b hb =>
    cases e : b x <;> simp [Strict,e]
  | half d => simp only [Strict,Nat.pow_succ]; omega

theorem peel (x y z : X) (h : Form m q)
    (hx : Strict m (q x)) (hy : Strict m (q y)) (hz : Strict m (q z)) :
    ∃ j, m=j+1 ∧ ∃ a r : X → Nat, Leaf j a ∧ Form j r ∧
      q x = a x + r x ∧ q y = a y + r y ∧ q z = a z + r z ∧
      q (tri x y z) = a (tri x y z) + r (tri x y z) := by
  induction h with
  | stop h => exact False.elim (leaf_out h x hx)
  | @test d f r g hg hf _ ih =>
    have avoid (t : X) (ht : Strict d (if g t then f t else r t)) : g t = false := by
      cases e : g t
      · rfl
      · simp [e] at ht
        exact False.elim (leaf_out hf t ht)
    have e1 := avoid x hx
    have e2 := avoid y hy
    have e3 := avoid z hz
    have e4 : g (tri x y z) = false := by rw [hg,e1,e2,e3]; rfl
    simp only [e1,e2,e3,e4,Bool.false_eq_true,if_false] at hx hy hz ⊢
    exact ih hx hy hz
  | @takeHalf d a r ha hr =>
    exact ⟨d,rfl,a,r,ha,hr,rfl,rfl,rfl,rfl⟩

theorem privateStep (x y z : X) (h : Form (m+1) q)
    (hx : Strict (m+1) (q x)) (hy : Strict (m+1) (q y))
    (hz : Strict (m+1) (q z)) :
    ∃ a r : X → Nat, Leaf m a ∧ Form m r ∧
      q x = a x + r x ∧ q y = a y + r y ∧ q z = a z + r z ∧
      q (tri x y z) = a (tri x y z) + r (tri x y z) := by
  obtain ⟨j,he,tail⟩ := peel x y z h hx hy hz
  cases Nat.succ.inj he
  exact tail

theorem offset (x y z : X) (h : Form (m+2) q)
    (hx : 0 < q x ∧ q x < 2^m)
    (hy : 0 < q y ∧ q y < 2^(m+1))
    (hz : Strict (m+2) (q z)) :
    ∃ r : X → Nat, Form (m+1) r ∧ r x = q x ∧ r y = q y ∧
      (if q z < 2^(m+1)
       then q z = r z ∧ q (tri x y z) = r (tri x y z)
       else q z = 2^(m+1) + r z ∧ q (tri x y z) = 2^(m+1) + r (tri x y z)) := by
  have openx : Strict (m+2) (q x) := by
    simp only [Strict,Nat.pow_succ] at *; omega
  have openy : Strict (m+2) (q y) := by
    simp only [Strict,Nat.pow_succ] at *; omega
  obtain ⟨a,r,ha,hr,ex,ey,ez,et⟩ := privateStep x y z h openx openy hz
  cases ha with
  | half d => dsimp only at ex; omega
  | @endpoint d b hb =>
    have bx : b x = false := by
      cases v : b x
      · rfl
      · simp [v,Nat.pow_succ] at ex; omega
    have by' : b y = false := by
      cases v : b y
      · rfl
      · simp [v] at ey; omega
    simp only [hb x y z,bx,by',Bool.toNat_false,Nat.zero_mul,Nat.zero_add] at ex ey et
    refine ⟨r,hr,ex.symm,ey.symm,?_⟩
    have rz := hr.bound z
    cases v : b z <;> simp [v,tri_bool] at ez et
    · have lt : q z < 2^(m+1) := by simp only [Strict,Nat.pow_succ] at *; omega
      rw [if_pos lt]; exact ⟨ez,et⟩
    · have ge : ¬ q z < 2^(m+1) := by omega
      rw [if_neg ge]; exact ⟨ez,et⟩

theorem lowerBase (x y z : X) (h : Form 2 q) (hx : q x = 1)
    (hy : q y = 1) (hz : q z = 3) : 1 ≤ q (tri x y z) := by
  obtain ⟨a,r,ha,hr,ex,ey,ez,et⟩ := privateStep (m:=1) x y z h
    (hx.symm ▸ (by unfold Strict; decide : Strict 2 1)) (hy.symm ▸ (by unfold Strict; decide : Strict 2 1))
    (hz.symm ▸ (by unfold Strict; decide : Strict 2 3))
  cases ha with
  | half d => dsimp only at et; omega
  | @endpoint d b hb =>
    have rz := hr.bound z
    rw [hx] at ex; rw [hy] at ey; rw [hz] at ez
    dsimp only at et
    rw [hb x y z] at et
    cases bx : b x <;> cases by' : b y <;> cases bz : b z <;>
      simp [bx,by',bz,tri_bool] at ex ey ez et <;> omega

#print axioms AffineCount.Fourth.offset
end Fourth
end AffineCount
