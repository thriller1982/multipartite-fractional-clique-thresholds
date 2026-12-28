module
public import Prices
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def agrees (u v : J r n) := ∀ i ∈ changes u,v.val i = u.val i

theorem changesSub {u v : J r n} (h : agrees u v) : changes u ⊆ changes v := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,by rw [h i hi];exact (mem_filter.mp hi).2⟩

theorem changesStrict {u v : J r n} (h : agrees u v) (hne : v ≠ u) :
    (changes u).card < (changes v).card := by
  apply card_lt_card
  refine ⟨changesSub h,?_⟩
  intro hs
  apply hne
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ changes u
  · exact h i hi
  have hv : i ∉ changes v := fun hm => hi (hs hm)
  simp [changes] at hi hv
  exact Fin.ext (hv.trans hi.symm)

def zeta : (J r n → ℝ) →ₗ[ℝ] (J r n → ℝ) where
  toFun w u := ∑ v,if agrees u v then w v else 0
  map_add' x y := by ext;simp [ite_add_zero,sum_add_distrib]
  map_smul' c x := by ext;simp [mul_sum,mul_ite]

theorem zetaOnto (r n : ℕ) : Function.Surjective (zeta (r := r) (n := n)) := by
  apply LinearMap.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  by_contra hne
  let S := univ.filter fun u => w u ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨u,h⟩ := Function.ne_iff.mp hne
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨u,hu,hm⟩ := exists_max_image S (fun i => (changes i).card) hs
  have he : (∑ v,if agrees u v then w v else 0) = 0 := congrFun hw u
  rw [sum_eq_single_of_mem u (mem_univ _),ite_eq_left (show agrees u u from fun _ _ => rfl)] at he
  · exact (mem_filter.mp hu).2 he
  intro v _ hv
  split
  next h =>
    by_contra hh
    exact (changesStrict h hv).not_ge (hm v (mem_filter.mpr ⟨mem_univ _,hh⟩))
  exact rfl

end Formula
end
end
end Multipartite
