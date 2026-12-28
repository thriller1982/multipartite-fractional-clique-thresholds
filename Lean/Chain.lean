module
public import Obstruction
public import Midpoints
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

def clone (T : Table r n) (s : ℕ) : Table r (n*s) where
  val i x j y := T.val i (finProdFinEquiv.symm x).1 j (finProdFinEquiv.symm y).1
  symm _ _ _ _ := T.symm _ _ _ _
  bounds _ _ _ _ := T.bounds _ _ _ _

theorem cloneAvg (T : Table r n) {s : ℕ} (hs : 0 < s) (i x j) :
    avg (clone T s) i x j = avg T i (finProdFinEquiv.symm x).1 j := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  unfold avg
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin n × Fin s ≃ _),Fintype.sum_prod_type]
  simp only [clone,Equiv.symm_apply_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,← mul_sum]
  rw [mul_comm (n:ℝ),mul_div_mul_left _ _ hs'.ne']

theorem collapse (T : Table r n) {s : ℕ} (hs : 0 < s) (h : Representable (clone T s)) :
    Representable T := by
  obtain ⟨w,hw,he⟩ := h
  let π := fun (t : Word r (n*s)) i => (finProdFinEquiv.symm (t i)).1
  let v := fun a : Word r n => ∑ t, if π t = a then w t else 0
  have hp : 0 < (s:ℝ)*s := mul_pos (by exact_mod_cast hs) (by exact_mod_cast hs)
  refine ⟨fun a => v a / (s*s : ℝ),fun a => div_nonneg
    (sum_nonneg fun t _ => by split; exact hw t; exact le_rfl) hp.le,?_⟩
  · intro i x j y hij
    let q := fun (a : Word r n) => a i = x ∧ a j = y
    have aux (a : Word r n) :
        (if a i = x ∧ a j = y then v a / (s*s : ℝ) else 0) =
          (∑ t,if π t = a then (if q (π t) then w t else 0) else 0) * ((s:ℝ)*s)⁻¹ := by
      rw [← div_eq_mul_inv]
      by_cases hq : q a
      · rw [ite_eq_left hq]; congr 1
        apply sum_congr rfl; intro t _
        by_cases hh : π t = a <;> simp [hh,hq]
      · rw [ite_eq_right hq, sum_eq_zero, zero_div]
        intro t _
        by_cases hh : π t = a <;> simp [hh,hq]
    simp_rw [aux]
    rw [← sum_mul,sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    let B := fun (b : Fin s × Fin s) (t : Word r (n*s)) =>
      if t i = finProdFinEquiv (x,b.1) ∧ t j = finProdFinEquiv (y,b.2) then w t else 0
    have hB (b : Fin s × Fin s) : ∑ t,B b t = T.val i x j y := by
      have eq := he i (finProdFinEquiv (x,b.1)) j (finProdFinEquiv (y,b.2)) hij
      simpa only [clone,Equiv.symm_apply_apply] using eq
    have ht (t : Word r (n*s)) : (if q (π t) then w t else 0) = ∑ b,B b t := by
      let a : Fin n × Fin s := finProdFinEquiv.symm (t i)
      let c : Fin n × Fin s := finProdFinEquiv.symm (t j)
      rw [sum_eq_single_of_mem (a.2,c.2) (mem_univ _)]
      · simp only [B,← Equiv.symm_apply_eq]
        simp [q,π,a,c]
      · rintro ⟨b,d⟩ _ hn
        unfold B; split
        next hh =>
          exfalso
          apply hn
          apply Prod.ext
          · exact (congrArg Prod.snd ((Equiv.symm_apply_eq _).mpr hh.1)).symm
          · exact (congrArg Prod.snd ((Equiv.symm_apply_eq _).mpr hh.2)).symm
        exact rfl
    simp_rw [ht]
    rw [sum_comm]; simp_rw [hB]
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul]
    field_simp


theorem cloneW (r n : ℕ) {s : ℕ} (hs : 0 < s) : W r n ≤ W r (n*s) := by
  refine csSup_le (show (values r n).Nonempty from ⟨0,Set.mem_insert _ _⟩) ?_
  rintro x (hz|⟨hx,T,ht,hd,hbad⟩)
  · rw [hz];exact (W_bounds r _).1
  refine le_csSup (show BddAbove (values r (n*s)) from ⟨1,valuesBound r _⟩)
    (Or.inr ⟨hx,clone T s,?_,?_,fun hh => hbad (collapse T hs hh)⟩)
  · intro i a j k hij hik
    rw [cloneAvg T hs,cloneAvg T hs,ht i _ j k hij hik]
  · intro i a j hij;rw [cloneAvg T hs];exact hd _ _ _ hij

theorem W_le_threshold (hr : 3 ≤ r) (hn : 0 < n) : W r n ≤ threshold r := by
  by_contra! h
  let ε := W r n-threshold r
  have he : 0 < ε := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt (33/ε)
  let s := k+64
  have hs : 0 < s := by unfold s;omega
  have h1 : s ≤ n*s := Nat.le_mul_of_pos_left _ hn
  have h2 : 64 ≤ n*s := by unfold s at *;omega
  have h3 : (k:ℝ) ≤ ((n*s:ℕ):ℝ) := by exact_mod_cast (show k ≤ n*s by unfold s at *;omega)
  have hi : 33/((n*s:ℕ):ℝ) < ε := by
    have hp : 0 < ((n*s:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hn hs
    exact (div_lt_iff₀' hp).mpr ((div_lt_iff₀ he).mp (hk.trans_le h3))
  unfold ε at hi
  linarith [cloneW r n hs,rounding r (n*s) hr h2,ratio_le hr (n*s)]

theorem remaining (hf : FixedParts) (hg : GrowingParts) (hp : ProfileAccuracy) :
    MainResult := rateReduction rounding hf hg (momentOfProfile hp)

#print axioms cloneW
#print axioms W_le_threshold
#print axioms remaining
end
end
end Multipartite
