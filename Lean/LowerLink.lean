module
public import Saturation
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

theorem lowerLink (hr : 3 ≤ r) (hn : 0 < n) (X T : Table r n) (v : Costs r n)
    (hv : ∀ x,0 ≤ wordPrice v x) {p e L d : ℝ}
    (he : 0 < e) (he' : e < 1) (hl : 0 ≤ L) (hL : L*(1-p) ≤ 1-e)
    (hf : ∀ i x j,i ≠ j → p ≤ avg X i x j) (i a)
    (hd : 0 < d) (hd' : d ≤ n) (hdL : ((r:ℝ)-1)*n ≤ L*d)
    (hm : ∀ j,i ≠ j → ∑ b,T.val i a j b = d) :
    -2*netRow T v i a ≤ n*((r:ℝ)^2*((L/n)^2*(2/e)*expense X v)) := by
  let S := univ.erase i
  have hcard : (S.card:ℝ) = (r:ℝ)-1 := by
    simp [S,card_erase_of_mem,Nat.cast_sub (by omega : 1 ≤ r)]
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < (S.card:ℝ) := by linarith
  let w := fun j b => (S.card:ℝ)/d*T.val i a j b
  let f := fun j b => 2*edgeCost v i a j b
  have hw (j b) : 0 ≤ w j b := mul_nonneg (by positivity) (T.bounds _ _ _ _).1
  have hu (j) (_ : j ∈ S) (b) : w j b ≤ L/n := by
    refine (mul_le_of_le_one_right (by positivity : 0 ≤ (S.card:ℝ)/d) (T.bounds i a j b).2).trans ?_
    rw [div_le_div_iff₀ hd (by exact_mod_cast hn : 0 < (n:ℝ)),hcard]
    exact hdL
  have hs (j) (hj : j ∈ S) : ∑ b,w j b = (S.card:ℝ) := by
    unfold w
    rw [← mul_sum,hm j (mem_erase.mp hj).1.symm,div_mul_cancel₀ _ hd.ne']
  obtain ⟨x,_,hx⟩ := linkChoice hn X v he he' hl hL hf S (fun _ => ∅) w f
    (fun _ _ => 0) hw hu (fun _ _ => le_rfl) hs (by simp)
  let _ : NeZero n := ⟨hn.ne'⟩
  have hq := orderStart w f hw hs
  have heq : (∑ j ∈ S,∑ b,w j b*f j b)/(S.card:ℝ) = 2*netRow T v i a/d := by
    have hj : netRow T v i a = ∑ j ∈ S,∑ b,T.val i a j b*edgeCost v i a j b := by
      unfold netRow
      rw [← add_sum_erase _ _ (mem_univ i)]
      simp [edgeCost,S]
    rw [hj]
    have hh (j b) : w j b*f j b = ((S.card:ℝ)/d*2)*(T.val i a j b*edgeCost v i a j b) := by
      unfold w f;ring
    simp_rw [hh,← mul_sum]
    field_simp
  rw [heq] at hq
  have hv' : 0 ≤ piece v univ (Function.update x i a) := by
    rw [piece,directedSum]
    exact mul_nonneg (by norm_num) (hv _)
  rw [pieceErase _ _ _ i (mem_univ i),Function.update_self,pieceUpdate _ _ _ _ (notMem_erase _ _) _,
    mul_sum,sum_congr rfl (fun j hj => show 2*edgeCost v i a j (Function.update x i a j) = f j (x j)
      by rw [Function.update_of_ne (mem_erase.mp hj).1])] at hv'
  simp only [add_zero,spent,mul_zero,sum_const_zero] at hx
  change 0 ≤ (∑ j ∈ S,f j (x j)) + piece v S x at hv'
  let z := (L/n)^2*(2/e)*expense X v
  have hz : 0 ≤ z := mul_nonneg (by positivity) (expenseNonneg _ _)
  have h1 : -(2*netRow T v i a)/d ≤ (S.card:ℝ)^2*z := by unfold z;rw [neg_div];linarith
  have h2 := (div_le_iff₀ hd).mp h1
  rw [neg_mul,mul_comm (n:ℝ)]
  exact h2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    hpos.le (by linarith : (S.card:ℝ) ≤ r) 2) hz) hd' hd.le (by positivity))

end Formula
end
end
end Multipartite
