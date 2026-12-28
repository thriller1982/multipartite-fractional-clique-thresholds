module
public import PairProjection
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem hullWeights (v : ι → κ → ℝ) (x : κ → ℝ)
    (h : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : ι → ℝ, Urn.simplex w ∧ ∀ j, (∑ i,w i * v i j) = x j := by
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,hs,he⟩ := h
  rw [affineCombination_eq_linear_combination _ _ _ hs] at he
  refine ⟨fun i => if i ∈ s then w i else 0,⟨fun i => ?_,?_⟩,?_⟩
  · dsimp only
    split
    next hi => exact hw i hi
    exact le_rfl
  · simpa [← sum_filter] using hs
  intro j
  simpa [sum_apply,ite_mul,← sum_filter] using congrFun he j

theorem hullDual (v : ι → κ → ℝ) (x : κ → ℝ)
    (hv : ∀ i,∑ j,v i j = 1) (hx : ∑ j,x j = 1)
    (hp : ∀ c : κ → ℝ, (∀ i,0 < ∑ j,c j * v i j) → 0 ≤ ∑ j,c j*x j) :
    ∃ w : ι → ℝ, Urn.simplex w ∧ ∀ j, (∑ i,w i * v i j) = x j := by
  apply hullWeights
  by_contra h
  obtain ⟨f,u,hl,hu⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Set.range v)) ((Set.finite_range v).isCompact_convexHull ℝ).isClosed h
  let c := fun j : κ => f (Pi.single j 1) - u
  have he (y : κ → ℝ) (hy : ∑ j,y j = 1) : ∑ j,c j*y j = f y-u := by
    have hy' : (∑ j,y j • Pi.single j (1:ℝ)) = y := by funext j;simp [Pi.single_apply]
    have hf := congrArg f hy'
    simp only [map_sum,map_smul,smul_eq_mul] at hf
    simp only [c,sub_mul,sum_sub_distrib,← mul_sum,hy,mul_one]
    rw [← hf]
    simp_rw [mul_comm (y _) (f _)]
  have hg := hp c fun i => by
    rw [he _ (hv i)]
    exact sub_pos.mpr (hu _ (subset_convexHull ℝ _ (Set.mem_range_self i)))
  rw [he _ hx] at hg
  exact (not_lt.mpr (sub_nonneg.mp hg)) hl

end Formula
end
end
end Multipartite
