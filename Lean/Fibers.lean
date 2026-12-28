module
public import StrictMoment
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial

def changes (u : J r n) := univ.filter fun i => (u.val i).val ≠ 0

theorem fiberOf (hr : 3 ≤ r) (u : J r n) :
    ∃ p : Pair r, changes u ⊆ {p.val.1,p.val.2} := by
  obtain ⟨s,h,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (changes u)) u.property
    (by simp;omega)
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne hij with h1|h1
  · exact ⟨⟨(i,j),h1⟩,h⟩
  · exact ⟨⟨(j,i),h1⟩,by change changes u ⊆ {j,i};rw [pair_comm];exact h⟩

theorem fiberOrder (u v : J r n) (p : Pair r) (hp : changes u ⊆ {p.val.1,p.val.2})
    (he : v.val p.val.1 = u.val p.val.1 ∧ v.val p.val.2 = u.val p.val.2)
    (hne : v ≠ u) : (changes u).card < (changes v).card := by
  have eq (i) (hi : i ∈ changes u) : v.val i = u.val i := by
    have h := hp hi
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact he.1
    · exact he.2
  apply card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,by rw [eq i hi];exact (mem_filter.mp hi).2⟩,?_⟩
  intro hw
  apply hne
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ changes u
  · exact eq i hi
  have hv : i ∉ changes v := fun h => hi (hw h)
  simp [changes] at hv hi
  exact Fin.ext (hv.trans hi.symm)

def coordinates (t : ℝ) : (Label r n → ℝ) →ₗ[ℝ] (J r n → ℝ) where
  toFun w u := ∑ l,w l*point t l u.val
  map_add' x y := by ext;simp [add_mul,sum_add_distrib]
  map_smul' a x := by ext;simp [mul_sum,mul_assoc]

theorem coordEval (t : ℝ) (w : Label r n → ℝ) (u : J r n) :
    eval w (affine t u.val) = coordinates t w u := by
  simp [affine,coordinates]

theorem coordsOnto (hr : 3 ≤ r) (hn : 0 < n) (t : ℝ) :
    Function.Surjective (coordinates (r := r) (n := n) t) := by
  let S := LinearMap.range (coordinates (r := r) (n := n) t)
  have units (k : ℕ) (u : J r n) (hk : 2-(changes u).card = k) :
      Pi.single u (1:ℝ) ∈ S := by
    induction k using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      obtain ⟨p,hp⟩ := fiberOf hr u
      let l : Label r n := (none,p,u.val p.val.1,u.val p.val.2)
      let f : J r n → ℝ := fun v =>
        if v.val p.val.1 = u.val p.val.1 ∧ v.val p.val.2 = u.val p.val.2 then 1 else 0
      have hf : f ∈ S := by
        refine ⟨Pi.single l ((n:ℝ)^(r-2)),?_⟩
        funext v
        have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
        simp only [coordinates,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,ite_mul,
          zero_mul,sum_ite_eq',mem_univ,ite_true]
        unfold l f
        simp [point,mul_ite,hpos.ne']
      have hg : (∑ v ∈ univ.erase u,f v • Pi.single v (1:ℝ)) ∈ S := by
        apply Submodule.sum_mem
        intro v hv
        by_cases he : v.val p.val.1 = u.val p.val.1 ∧ v.val p.val.2 = u.val p.val.2
        · apply S.smul_mem
          have h1 := fiberOrder u v p hp he (mem_erase.mp hv).1
          have h2 : (changes v).card ≤ 2 := v.property
          exact ih _ (show 2-(changes v).card < k by omega) v rfl
        · simp [f,he]
      have hu : f u = 1 := by simp [f]
      have heq : Pi.single u (1:ℝ) = f - ∑ v ∈ univ.erase u,f v • Pi.single v (1:ℝ) := by
        funext v
        by_cases h : v = u
        · subst v;simp [Pi.single_apply,hu]
        simp [Pi.single_apply,h]
      rw [heq];exact S.sub_mem hf hg
  intro x
  have he : x = ∑ u,x u • Pi.single u (1:ℝ) := by
    funext v;simp [Pi.single_apply]
  change x ∈ S
  rw [he]
  exact Submodule.sum_mem S (fun u _ => S.smul_mem _ (units _ u rfl))

theorem cardPair (r : ℕ) : Fintype.card (Pair r) = r.choose 2 := by
  have h (i : Fin r) : (∑ j : Fin r, if j < i then 1 else 0 : ℕ) = i.val := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [show (univ.filter fun j => j < i) = Iio i by ext;simp,Fin.card_Iio]
  have h2 : Fintype.card (Pair r) = ∑ p : Fin r × Fin r, if p.1 < p.2 then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one];exact Fintype.card_subtype _
  rw [h2,Fintype.sum_prod_type,sum_comm]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) r,Finset.sum_range_id,Nat.choose_two_right]

theorem cardLabel (r n : ℕ) : Fintype.card (Label r n) = R r n := by
  simp [Label,Single,Double,cardPair,R,D,sq,add_comm]

theorem cardWord (r n : ℕ) : Fintype.card (Word r n) = N r n := by
  simp [Word,N]

end Formula
end
end
end Multipartite
