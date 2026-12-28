module
public import WitnessSample
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

variable {α : Type} [Fintype α]

def prefixScore (w f : α → ℝ) (k c : ℝ) := k*c-∑ x,w x*max (c-f x) 0
def prefixCost (w f : α → ℝ) (k : ℝ) := ⨆ c : ℝ,prefixScore w f k c

theorem prefixScoreBounds {w : α → ℝ} (hw : ∀ x,0 ≤ w x) (f : α → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ ∑ x,w x) (c : ℝ) :
    prefixScore w f k c ≤ ∑ x,w x*|f x| := by
  unfold prefixScore
  rw [sub_le_iff_le_add,← sum_add_distrib]
  rcases le_total c 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hk h).trans
      (sum_nonneg fun x _ => add_nonneg (mul_nonneg (hw x) (abs_nonneg _))
        (mul_nonneg (hw x) (le_max_right _ _)))
  refine (mul_le_mul_of_nonneg_right hk' h).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (f x),le_max_left (c-f x) 0]) (hw x)

theorem prefixScoreLE {w : α → ℝ} (hw : ∀ x,0 ≤ w x) (f : α → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ ∑ x,w x) (c : ℝ) :
    prefixScore w f k c ≤ prefixCost w f k := by
  apply le_ciSup _ c
  exact ⟨_,Set.forall_mem_range.mpr (prefixScoreBounds hw f hk hk')⟩

theorem prefixTotal {w : α → ℝ} (hw : ∀ x,0 ≤ w x) (f : α → ℝ) :
    prefixCost w f (∑ x,w x) ≤ ∑ x,w x*f x := by
  apply ciSup_le
  intro c
  unfold prefixScore
  rw [sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (c-f x) 0]) (hw x)

theorem prefixStart [Nonempty α] {w : α → ℝ} (hw : ∀ x,0 ≤ w x) (f : α → ℝ) :
    0 ≤ prefixCost w f 0 := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ f univ_nonempty
  refine le_trans ?_ (prefixScoreLE hw f le_rfl (sum_nonneg fun x _ => hw x) (f a))
  unfold prefixScore
  rw [sum_eq_zero (fun x hx => by rw [max_eq_right (sub_nonpos.mpr (ha x hx)),mul_zero])]
  simp

theorem chooseCheap {w : α → ℝ} (hw : ∀ x,0 ≤ w x) (f g : α → ℝ) (hg : ∀ x,0 ≤ g x)
    (S : Finset α) {k : ℝ} (hk : ∑ x ∈ S,w x ≤ k) (hk' : k+1 ≤ ∑ x,w x) :
    ∃ x,x ∉ S ∧ f x+g x ≤ prefixCost w f (k+1)-prefixCost w f k+∑ x,w x*g x := by
  classical
  have hn : Sᶜ.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hs : S = univ := by simpa using congrArg (fun t : Finset α => tᶜ) he
    rw [hs] at hk
    linarith
  obtain ⟨a,ha,hmin⟩ := exists_min_image Sᶜ (fun x => f x+g x) hn
  let c := f a+g a
  refine ⟨a,mem_compl.mp ha,?_⟩
  change c ≤ _
  have h0 : 0 ≤ k := (sum_nonneg fun x _ => hw x).trans hk
  suffices prefixCost w f k ≤ prefixCost w f (k+1)-c+∑ x,w x*g x by linarith
  apply ciSup_le
  intro d
  have hu := prefixScoreLE hw f (by linarith : 0 ≤ k+1) hk'
  rcases le_total c d with h|h
  · have hp := sum_nonneg (s := univ) (fun x _ => mul_nonneg (hw x) (hg x))
    have hd := hu d
    unfold prefixScore at *
    linarith
  have hb (x) : w x*max (c-f x) 0 - w x*max (d-f x) 0 ≤
      (if x ∈ S then w x*(c-d) else 0) + w x*g x := by
    rw [← mul_sub]
    split
    next hx =>
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      have h1 := le_max_left (d-f x) 0
      have h2 := le_max_right (d-f x) 0
      rcases max_choice (c-f x) 0 with he|he <;> linarith [hg x]
    next hx =>
      rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      have h1 : c ≤ f x+g x := hmin x (mem_compl.mpr hx)
      have h2 := le_max_right (d-f x) 0
      rcases max_choice (c-f x) 0 with he|he <;> linarith [hg x]
  have hs := sum_le_sum (s := univ) (fun x _ => hb x)
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul] at hs
  have hc := hu c
  unfold prefixScore at *
  linarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h)]

end Formula
end
end
end Multipartite
