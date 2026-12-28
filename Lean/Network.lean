module
public import Targets
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

abbrev EdgeIndex (r n : ℕ) := {p : Fin r × Fin r // p.1 < p.2} × Fin n × Fin n
abbrev Network (r n : ℕ) := EdgeIndex r n → ℝ
abbrev LineIndex (r n : ℕ) := {p : Fin r × Fin r // p.1 < p.2} × Fin n

def left (a : EdgeIndex r n) : LineIndex r n := (a.1,a.2.1)
def right (a : EdgeIndex r n) : LineIndex r n := (a.1,a.2.2)

def induce (T : Table r n) : Network r n := fun a => T.val a.1.val.1 a.2.1 a.1.val.2 a.2.2
def HasWeights (X : Network r n) :=
  ∃ w : Word r n → ℝ,(∀ t,0 ≤ w t) ∧ ∀ a : EdgeIndex r n,
    (∑ t : Word r n, if t a.1.val.1 = a.2.1 ∧ t a.1.val.2 = a.2.2 then w t else 0) = X a

theorem mixWeights : StableMix (HasWeights (r := r) (n := n)) := by
  rintro x y ⟨w,hw,hx⟩ ⟨v,hv,hy⟩ a b ha hb _
  refine ⟨fun t => a*w t+b*v t,fun t => add_nonneg (mul_nonneg ha (hw t)) (mul_nonneg hb (hv t)),?_⟩
  intro e
  change _ = a*x e + b*y e
  rw [← hx e,← hy e,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro t _; split <;> simp

theorem weights_iff (T : Table r n) : HasWeights (induce T) ↔ Representable T := by
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,?_⟩
    intro i x j y h
    rcases lt_or_gt_of_ne h with h1|h1
    · exact he (⟨(i,j),h1⟩,x,y)
    · rw [T.symm]; simpa only [induce,and_comm] using he (⟨(j,i),h1⟩,y,x)
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw,fun a => he _ _ _ _ a.1.property.ne⟩

theorem sliceLeft (X : Network r n) (i : LineIndex r n) :
    slice left X i = ∑ y,X (i.1,i.2,y) := by
  have h : univ.filter (fun a : EdgeIndex r n => left a = i) =
      univ.image (fun y => (i.1,i.2,y) : Fin n → EdgeIndex r n) := by
    ext ⟨p,x,y⟩; obtain ⟨k,z⟩ := i; simp [left,eq_comm]
  unfold slice; rw [h,sum_image (by simp [Set.InjOn])]

theorem sliceRight (X : Network r n) (i : LineIndex r n) :
    slice right X i = ∑ x,X (i.1,x,i.2) := by
  have h : univ.filter (fun a : EdgeIndex r n => right a = i) =
      univ.image (fun x => (i.1,x,i.2) : Fin n → EdgeIndex r n) := by
    ext ⟨p,x,y⟩; obtain ⟨k,z⟩ := i; simp [right,eq_comm]
  unfold slice; rw [h,sum_image (by simp [Set.InjOn])]

def FromTargets (X : Network r n) (d : Vertex r n → ℝ) :=
  (∀ a : LineIndex r n,slice left X a = d (a.1.val.1,a.2)) ∧
  (∀ a : LineIndex r n,slice right X a = d (a.1.val.2,a.2))

def netAdj (X : Network r n) (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) : Bool :=
  if h : i < j then decide (X (⟨(i,j),h⟩,x,y) = 1) else
  if k : j < i then decide (X (⟨(j,i),k⟩,y,x) = 1) else false

def netGraph (X : Network r n) : Graph r n where
  adj := netAdj X
  symm i x j y := by
    rcases lt_trichotomy i j with h|h|h
    · simp [netAdj,h,not_lt.mpr h.le]
    · subst j; simp [netAdj]
    · simp [netAdj,h,not_lt.mpr h.le]
  within i x y := by simp [netAdj]

theorem netRecover {X : Network r n} (hx : BinaryVector X) :
    induce (binary (netGraph X)) = X := by
  funext a; obtain ⟨⟨⟨i,j⟩,h⟩,x,y⟩ := a
  have hh : i < j := h
  rcases hx (⟨(i,j),h⟩,x,y) with h1|h1 <;> simp [induce,binary,netGraph,netAdj,hh,h1]

theorem netDegrees {X : Network r n} {d : Vertex r n → ℝ} (hx : BinaryVector X)
    (hd : FromTargets X d) (i x j) (h : i ≠ j) : (deg (netGraph X) i x j : ℝ) = d (i,x) := by
  have hh : (deg (netGraph X) i x j : ℝ) = ∑ y,(binary (netGraph X)).val i x j y := by
    simp [deg,binary]
  rw [hh]
  rcases lt_or_gt_of_ne h with h1|h1
  · have ht := hd.1 (⟨(i,j),h1⟩,x)
    rw [sliceLeft,← netRecover hx] at ht; exact ht
  · have ht := hd.2 (⟨(j,i),h1⟩,x)
    rw [sliceRight,← netRecover hx] at ht
    simp_rw [(binary (netGraph X)).symm i x j]; exact ht

theorem networkRounding {X : Network r n} {d : Vertex r n → ℝ} (hx : Boxed X)
    (hd : FromTargets X d) (ht : ∀ i,Whole (d i)) (ha : ∀ i,(A r n : ℝ) < d i)
    (hb : A r n < n) : HasWeights X := by
  apply binaryRounding left right X hx (fun i => by rw [hd.1]; exact ht _)
    (fun i => by rw [hd.2]; exact ht _) HasWeights mixWeights
  intro Y hy hl hr
  have hy' : FromTargets Y d := ⟨by rw [hl];exact hd.1,by rw [hr];exact hd.2⟩
  have eq := netDegrees hy hy'
  rw [← netRecover hy,weights_iff,binary_iff]
  by_contra hn
  have hA : A r n+1 ≤ A r n := by
    apply le_A hb
    refine ⟨netGraph Y,?_,?_,hn⟩
    · intro i x j k hij hik
      exact_mod_cast (eq i x j hij).trans (eq i x k hik).symm
    · intro i x j hij
      have hlt : (A r n:ℝ) < deg (netGraph Y) i x j := (ha (i,x)).trans_eq (eq i x j hij).symm
      exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
  omega

#print axioms networkRounding
end
end
end Multipartite
