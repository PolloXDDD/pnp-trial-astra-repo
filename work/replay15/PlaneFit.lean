/-
  Completing three public counts by an explicit two-state construction.
  The resulting upper bound is independent of the fourth input.
-/
import CornerBound
set_option autoImplicit false
namespace AffineCount.Fourth
variable {m a b c L : Nat}

def Fit (m a b c L : Nat) : Prop :=
  ∃ q : Two → Nat, Form m q ∧ q ff = a ∧ q ft = b ∧ q tf = c ∧ q tt ≤ L

def Total (m L : Nat) : Prop :=
  ∀ a b c : Nat, a ≤ 2^m → b ≤ 2^m → c ≤ 2^m → Fit m a b c L

theorem Fit.mono (h : Fit m a b c L) {K : Nat} (hk : L ≤ K) :
    Fit m a b c K := by
  obtain ⟨q,hq,r,s,t,u⟩ := h
  exact ⟨q,hq,r,s,t,Nat.le_trans u hk⟩

theorem Fit.more {n : Nat} (h : Fit m a b c L) (hm : m ≤ n) : Fit n a b c L := by
  obtain ⟨q,hq,r,s,t,u⟩ := h
  exact ⟨q,hq.raiseDim hm,r,s,t,u⟩

theorem Fit.machine (h : Fit m a b c L) :
    ∃ f : Two × V m → Bool, Computable2 f ∧ count m f ff = a ∧ count m f ft = b ∧
      count m f tf = c ∧ count m f tt ≤ L := by
  obtain ⟨q,hq,r,s,t,u⟩ := h
  obtain ⟨f,hf,he⟩ := (form_iff_machine m q).mp hq
  exact ⟨f,hf,by rw [he,r],by rw [he,s],by rw [he,t],by rw [he]; exact u⟩

theorem base0 : Total 0 0 := by
  intro a b c ha hb hc
  have decode (v : Nat) (h : v ≤ 2^0) : (decide (v=1)).toNat=v := by
    rcases (show v=0 ∨ v=1 by omega) with e|e <;> subst v <;> decide
  let f : Two → Bool := fun x =>
    if x.1 then (if x.2 then false else decide (c=1))
    else if x.2 then decide (b=1) else decide (a=1)
  have u : Flag (fun x : Two × V 0 => f x.1) := (two_flag f).pre aFst
  refine ⟨_,form_count u,?_,?_,?_,?_⟩ <;>
    simp [count,weight,ff,ft,tf,tt,f,decode a ha,decode b hb,decode c hc]

theorem digit (ha : a ≤ 2^(m+1)) : ∃ e : Bool, ∃ v : Nat,
    v ≤ 2^m ∧ e.toNat*2^m + v = a := by
  by_cases J : a ≤ 2^m
  · exact ⟨false,a,J,by simp⟩
  · rw [Nat.pow_succ] at ha
    exact ⟨true,a-2^m,by omega,by simp; omega⟩

theorem enlarge (h : Total m L) : Total (m+1) (2^m+L) := by
  intro a b c ha hb hc
  obtain ⟨i,a',ia,ea⟩ := digit ha
  obtain ⟨j,b',jb,eb⟩ := digit hb
  obtain ⟨k,c',kc,ec⟩ := digit hc
  obtain ⟨q,hq,r,s,t,u⟩ := h a' b' c' ia jb kc
  refine ⟨_,Form.takeHalf (Leaf.endpoint m (plane_bool i j k)) hq,?_,?_,?_,?_⟩
  · change i.toNat * 2^m + q ff = a
    rw [r,ea]
  · change j.toNat * 2^m + q ft = b
    rw [s,eb]
  · change k.toNat * 2^m + q tf = c
    rw [t,ec]
  · change (tri i j k).toNat * 2^m + q tt ≤ 2^m + L
    cases tri i j k <;> simp <;> omega

theorem ordinary (m : Nat) : Total m (2^m) := by
  induction m with
  | zero =>
    intro a b c ha hb hc
    exact (base0 a b c ha hb hc).mono (Nat.zero_le _)
  | succ m ih =>
    have h := enlarge ih
    rw [Nat.pow_succ, Nat.mul_two]
    exact h

theorem edge (ha : a ≤ 2^m) (hb : b ≤ 2^m) (hc : c ≤ 2^m)
    (e : a=0 ∨ a=2^m ∨ b=0 ∨ b=2^m ∨ c=0 ∨ c=2^m) :
    Fit m a b c 0 := by
  obtain ⟨q,hq,r,s,t,_⟩ := ordinary m a b c ha hb hc
  rcases e with e|e|e|e|e|e
  · refine ⟨_,Form.test (plane_bool true false false) (Leaf.endpoint m (aConst false)) hq,
      ?_,s,t,?_⟩ <;> simp [e,ff,tt,plane,tri_bool]
  · refine ⟨_,Form.test (plane_bool true false false) (Leaf.endpoint m (plane_bool true true false)) hq,
      ?_,s,t,?_⟩ <;> simp [e,ff,tt,plane,tri_bool]
  · refine ⟨_,Form.test (plane_bool false true false) (Leaf.endpoint m (aConst false)) hq,
      r,?_,t,?_⟩ <;> simp [e,ft,tt,plane,tri_bool]
  · refine ⟨_,Form.test (plane_bool false true false) (Leaf.endpoint m (plane_bool true true false)) hq,
      r,?_,t,?_⟩ <;> simp [e,ft,tt,plane,tri_bool]
  · refine ⟨_,Form.test (plane_bool false false true) (Leaf.endpoint m (aConst false)) hq,
      r,s,?_,?_⟩ <;> simp [e,tf,tt,plane,tri_bool]
  · refine ⟨_,Form.test (plane_bool false false true) (Leaf.endpoint m (plane_bool true false true)) hq,
      r,s,?_,?_⟩ <;> simp [e,tf,tt,plane,tri_bool]

theorem base1 : Total 1 0 := by
  intro a b c ha hb hc
  by_cases e : a=0 ∨ a=2^1 ∨ b=0 ∨ b=2^1 ∨ c=0 ∨ c=2^1
  · exact edge ha hb hc e
  · obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=1 ∧ c=1 := by omega
    obtain ⟨q,hq,r,s,t,u⟩ := base0 1 1 1 (by decide) (by decide) (by decide)
    refine ⟨_,Form.takeHalf (Leaf.endpoint 0 (aConst false)) hq,?_,?_,?_,?_⟩ <;> simp [r,s,t,u]

theorem base2 : Total 2 1 := by
  intro a b c ha hb hc
  by_cases e : a=0 ∨ a=2^2 ∨ b=0 ∨ b=2^2 ∨ c=0 ∨ c=2^2
  · exact (edge ha hb hc e).mono (Nat.zero_le _)
  · obtain ⟨q,hq,r,s,t,u⟩ := base1 (a-1) (b-1) (c-1) (by omega) (by omega) (by omega)
    refine ⟨_,Form.takeHalf (Leaf.half 0) hq,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

theorem upper (n : Nat) : Total (n+2) (2^(n+2)-3) := by
  induction n with
  | zero => exact base2
  | succ j ih =>
    have c := powpos j
    have e : 2^(j+1+2)-3 = 2^(j+2)+(2^(j+2)-3) := by
      simp only [Nat.pow_succ]; omega
    rw [e]
    exact enlarge ih

#print axioms AffineCount.Fourth.upper
end AffineCount.Fourth
