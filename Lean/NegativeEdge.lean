module
public import Anchored
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem negativeEdge (hr : 3 ≤ r) (hn : 0 < n) (X : Table r n) (v : Costs r n)
    (hv : ∀ x,0 ≤ wordPrice v x) {p e : ℝ} (he : 0 < e) (he' : e < 1)
    (hL : (r:ℝ)*(1-p) ≤ 1-e) (hf : ∀ i a j,i ≠ j → p ≤ avg X i a j)
    (i a j b) (h : i ≠ j) :
    -2*edgeCost v i a j b ≤
      ((r:ℝ)/n)*(2/e)*(loadRow X v i a+loadRow X v j b) +
      (r:ℝ)^2*(((r:ℝ)/n)^2*(2/e)*expense X v) := by
  let S := (univ.erase i).erase j
  have hc : (S.card:ℝ)+2 = r := by
    exact_mod_cast (show S.card+2 = r by
      simp only [S,card_erase_of_mem (mem_erase.mpr ⟨h.symm,mem_univ j⟩),
        card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin];omega)
  let B := fun k => avoid X e i a k ∪ avoid X e j b k
  let W := (r:ℝ)/n
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : 0 ≤ W := by unfold W;positivity
  have hb (k) (hk : k ∈ S) : ∑ _x ∈ B k,W ≤ (r:ℝ)-S.card := by
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1.symm
    have hkj := (mem_erase.mp hk).1.symm
    refine (forbiddenCost (fun _ => W) (fun _ => hw) _ _ 1
      (avoidMass he' (Nat.cast_nonneg r) hL hn i a k (hf i a k hki) _ (fun _ => le_rfl))
      (avoidMass he' (Nat.cast_nonneg r) hL hn j b k (hf j b k hkj) _ (fun _ => le_rfl))).trans ?_
    linarith
  let g := fun k y => 2*toll X v e i a k y+2*toll X v e j b k y
  have hg (k y) : 0 ≤ g k y := by
    have h1 := riskPos X v i a k y
    have h2 := riskPos X v j b k y
    unfold g toll;positivity
  obtain ⟨x,hx,hc'⟩ := linkChoice hn X v he he' (Nat.cast_nonneg r) hL hf S B
    (fun _ _ => W) (fun _ _ => 0) g (fun _ _ => hw) (fun _ _ _ => le_rfl) hg
    (s := r) (fun _ _ => by simp [W,mul_div_cancel₀ _ hp.ne']) hb
  let _ : NeZero n := ⟨hn.ne'⟩
  have h0 : leftCost S r (fun _ => prefixCost (fun _ : Fin n => W) (fun _ => 0)) ≤ 0 := by
    unfold leftCost
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply sum_nonpos
    intro k _
    have hh := prefixTotal (w := fun _ : Fin n => W) (fun _ => hw) (fun _ => 0)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero] at hh
    rw [show (n:ℝ)*W = r by unfold W;field_simp] at hh
    have h1 := prefixScoreLE (w := fun _ : Fin n => W) (fun _ => hw) (fun _ => 0)
      (show 0 ≤ (r:ℝ)-S.card by linarith)
      (by simp [W,mul_div_cancel₀ _ hp.ne']) 0
    simp [prefixScore] at h1
    exact sub_nonpos.mpr (hh.trans h1)
  have hs : spent S (fun _ _ => W) g ≤ W*(2/e)*(loadRow X v i a+loadRow X v j b) := by
    simp only [spent,g,mul_add,sum_add_distrib]
    exact add_le_add (tollLoad S X v he hw i a) (tollLoad S X v he hw j b)
  have ht := twoPinned v hv i a j b h x S rfl
  have hu := sum_le_sum (s := S) (fun k hk => show
      2*edgeCost v i a k (x k)+2*edgeCost v j b k (x k) ≤ 0+g k (x k) from by
    have hh := hx k hk
    simp only [B,mem_union,not_or] at hh
    unfold g
    linarith [tollCovers X v he i a k (x k) hh.1,tollCovers X v he j b k (x k) hh.2])
  have hle := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) S.card)
    (by linarith : (S.card:ℝ) ≤ r) 2
  have he0 := expenseNonneg X v
  have hle' := mul_le_mul_of_nonneg_right hle
    (show 0 ≤ ((r:ℝ)/n)^2*(2/e)*expense X v by positivity)
  unfold W at *
  linarith

end Formula
end
end
end Multipartite
