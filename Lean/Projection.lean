module
public import Flatten
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial

def block (I : Finset (Fin r)) (a : Word r n) :=
  univ.filter fun t : Word r n => ∀ i ∈ I,t i = a i

theorem blockSelf (I : Finset (Fin r)) (a : Word r n) : a ∈ block I a := by simp [block]

theorem blockEq {I : Finset (Fin r)} {a b : Word r n} (h : b ∈ block I a) :
    block I b = block I a := by
  ext c
  simp only [block,mem_filter,mem_univ,true_and] at h ⊢
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

def av (I : Finset (Fin r)) (z : Word r n → ℝ) (a : Word r n) :=
  eval z (average I a)

theorem avEq (I : Finset (Fin r)) (z : Word r n → ℝ) (a : Word r n) :
    av I z a = ((block I a).card:ℝ)⁻¹ * ∑ b ∈ block I a,z b := by
  simp [av,average,block]

theorem avFix (I : Finset (Fin r)) (z : Word r n → ℝ)
    (hz : ∀ a b,b ∈ block I a → z b = z a) : av I z = z := by
  funext a
  have hp : 0 < ((block I a).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨a,blockSelf I a⟩
  rw [avEq,sum_congr rfl (hz a),sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hp.ne']

theorem avSymm (I : Finset (Fin r)) (z w : Word r n → ℝ) :
    ∑ a,av I z a * w a = ∑ a,z a * av I w a := by
  simp only [avEq,block,mul_sum,sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : b ∈ block I a
  · have he := blockEq h
    have ha := blockSelf I a
    have hb : a ∈ block I b := by rwa [he]
    simp only [block,mem_filter,mem_univ,true_and] at h hb he
    simp only [ite_eq_left hb,ite_eq_left h,he]
    ring
  · have hb : a ∉ block I b := fun hh => h ((blockEq hh).symm ▸ blockSelf I b)
    simp only [block,mem_filter,mem_univ,true_and] at h hb
    simp [h,hb]

def proj (z : Word r n → ℝ) (a : Word r n) := eval z (project a)

theorem projEq (z : Word r n → ℝ) (a : Word r n) :
    proj z a = (∑ p : Pair r, av {p.val.1,p.val.2} z a) -
    ((r-2 : ℕ) : ℝ)*(∑ i,av {i} z a) +
    (((r-1).choose 2 : ℕ) : ℝ)*av ∅ z a := by
  simp [proj,project,av]

theorem projPairing (z w : Word r n → ℝ) :
    ∑ a,proj z a * w a = (∑ p : Pair r,∑ a,av {p.val.1,p.val.2} z a * w a) -
    ((r-2 : ℕ) : ℝ)*(∑ i,∑ a,av {i} z a * w a) +
    (((r-1).choose 2 : ℕ) : ℝ)*∑ a,av ∅ z a * w a := by
  simp only [projEq,add_mul,sub_mul,mul_assoc,sum_mul,sum_add_distrib,sum_sub_distrib,
    ← mul_sum]
  rw [sum_comm (s := univ) (t := (univ : Finset (Pair r))),
    sum_comm (s := univ) (t := (univ : Finset (Fin r)))]

theorem projSymm (z w : Word r n → ℝ) :
    ∑ a,proj z a * w a = ∑ a,z a * proj w a := by
  simp_rw [mul_comm (z _) (proj w _)]
  rw [projPairing,projPairing]
  simp_rw [avSymm _ z w,mul_comm (z _) (av _ w _)]

theorem projMass (hr : 3 ≤ r) (z : Word r n → ℝ) :
    ∑ a,eval z (project a) = ∑ a,z a := by
  simpa [proj,projConst hr] using projSymm z (fun _ => 1)

end Formula
end
end
end Multipartite
