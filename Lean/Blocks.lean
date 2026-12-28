module
public import Projection
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def supported (I : Finset (Fin r)) (z : Word r n → ℝ) :=
  ∀ a b,b ∈ block I a → z b = z a

theorem avSupported (I : Finset (Fin r)) (z : Word r n → ℝ) : supported I (av I z) := by
  intro a b h
  rw [avEq,avEq,blockEq h]

theorem supportedMono {I J : Finset (Fin r)} {z : Word r n → ℝ} (h : supported I z)
    (hs : I ⊆ J) : supported J z := by
  intro a b hb
  exact h a b (mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hb).2 i (hs hi)⟩)

theorem avInterSupport {I J : Finset (Fin r)} {z : Word r n → ℝ} (h : supported J z) :
    supported (I ∩ J) (av I z) := by
  intro a b hab
  let e : Word r n → Word r n := fun x i =>
    if i ∈ J then x i else Equiv.swap (a i) (b i) (x i)
  have he : Function.Involutive e := by
    intro x
    funext i
    by_cases hi : i ∈ J <;> simp [e,hi]
  have hf (x : Word r n) : e x ∈ block I a ↔ x ∈ block I b := by
    simp only [block,mem_filter,mem_univ,true_and]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    by_cases hj : i ∈ J
    · simp only [e,ite_eq_left hj,(mem_filter.mp hab).2 i (mem_inter.mpr ⟨hi,hj⟩)]
    · simp [e,hj,← Equiv.eq_symm_apply]
  rw [avEq,avEq,card_bij' (fun x _ => e x) (fun x _ => e x)
    (fun x hx => (hf x).mpr hx) (fun x hx => (hf _).mp (by rwa [he x]))
    (fun x _ => he x) (fun x _ => he x)]
  congr 1
  apply sum_bij (fun x _ => e x) (fun x hx => (hf x).mpr hx)
    (fun _ _ _ _ heq => he.injective heq) (fun x hx => ⟨e x,(hf _).mp (by rwa [he x]),he x⟩)
  exact fun x _ => (h x (e x) (mem_filter.mpr ⟨mem_univ _,fun i hi => by simp [e,hi]⟩)).symm

theorem avInter {J : Finset (Fin r)} {z : Word r n → ℝ}
    (h : supported J z) (I : Finset (Fin r)) : av I z = av (I ∩ J) z := by
  have e : av (I ∩ J) (av I z) = av I z := avFix _ _ (avInterSupport h)
  have f (w : Word r n → ℝ) : av I (av (I ∩ J) w) = av (I ∩ J) w :=
    avFix _ _ (supportedMono (avSupported _ _) inter_subset_left)
  have hh (w : Word r n → ℝ) : ∑ a,av I z a*w a = ∑ a,av (I ∩ J) z a*w a := by
    conv_lhs => rw [← e]
    rw [avSymm,avSymm I z,f,avSymm (I ∩ J) z]
  funext a
  simpa [Pi.single_apply] using hh (Pi.single a 1)

theorem sumPairs (hr : 3 ≤ r) (f : Fin r → ℝ) :
    ∑ p : Pair r, (f p.val.1 + f p.val.2) = ((r:ℝ)-1) * ∑ i,f i := by
  have he : (∑ p : Pair r, (f p.val.1 + f p.val.2)) =
      ∑ p : Fin r × Fin r,if p.1 < p.2 then f p.1 + f p.2 else 0 := by
    rw [← sum_filter]
    exact (sum_subtype (univ.filter fun p : Fin r × Fin r => p.1 < p.2)
      (by simp) (fun p => f p.1 + f p.2)).symm
  rw [he,Fintype.sum_prod_type]
  simp_rw [ite_add_zero]
  rw [sum_congr rfl (fun i _ => sum_add_distrib),sum_add_distrib]
  conv_lhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  have h (j : Fin r) : (if i < j then f i else 0) + (if j < i then f i else 0) =
      if j ≠ i then f i else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.not_gt,h.ne']
    · simp [h]
    · simp [h,h.not_gt,h.ne]
  simp_rw [h]
  rw [← sum_filter,show (univ.filter fun j => j ≠ i) = univ.erase i by ext;simp,
    sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]

end Formula
end
end
end Multipartite
