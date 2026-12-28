module
public import Chain
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}


def diagonalTable (r n : ℕ) (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) : Table r n where
  val _ x _ y := 1-if x = y then 1-b else 0
  symm _ x _ y := by simp [eq_comm]
  bounds _ x _ y := by split <;> constructor <;> linarith [hb.1,hb.2]

theorem diagonalBad (hn : 2 ≤ n) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : b*((n:ℝ)+2) < 2) : ¬ Representable (diagonalTable (n+1) n b hb) := by
  rintro ⟨w,hw,he⟩
  let c (x y : Fin n) : ℝ := if x = y then 1 else 0
  let f (t : Word (n+1) n) (i j : Fin (n+1)) := if i = j then (0:ℝ) else c (t i) (t j)*w t
  have lower (t : Word (n+1) n) : 2*w t ≤ ∑ i,∑ j,f t i j := by
    have hi : ¬Function.Injective t := by
      intro hh
      have h1 := Fintype.card_le_of_injective t hh
      simp at h1
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hij,hne⟩ := hi
    have hp (a d : Fin (n+1)) : 0 ≤ f t a d := by
      unfold f c;split;exact le_rfl
      split <;> simp [hw]
    have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset (Fin (n+1))))
      (f := fun a => ∑ d,f t a d) (fun a _ _ => sum_nonneg fun d _ => hp a d)
    rw [sum_pair hne] at h1
    have h2 := single_le_sum (f := f t i) (fun d _ => hp i d) (mem_univ j)
    have h3 := single_le_sum (f := f t j) (fun d _ => hp j d) (mem_univ i)
    simp only [f,c,ite_eq_right hne,ite_eq_right hne.symm,hij,ite_true,one_mul] at h2 h3
    unfold f c at h1 ⊢
    rw [hij] at h1
    linarith
  have pair (i j : Fin (n+1)) : ∑ t,f t i j = if i = j then 0 else (n:ℝ)*b := by
    split
    · rename_i h';simp [f,h']
    · rename_i h'
      simp only [f,ite_eq_right h']
      rw [evaluatePair _ w i j (fun x y => he i x j y h') c]
      simp [c,diagonalTable,ite_mul]
  have total := evaluatePair _ w 0 1 (fun x y => he 0 x 1 y (by
    have : NeZero n := ⟨by omega⟩
    exact zero_ne_one)) (fun _ _ => 1)
  simp [diagonalTable,sum_sub_distrib] at total
  have ht := sum_le_sum (s := univ) (fun t _ => lower t)
  rw [← mul_sum,total,sum_comm] at ht
  simp_rw [sum_comm (s := (univ : Finset (Word (n+1) n))) (t := (univ : Finset (Fin (n+1)))),pair] at ht
  have row (i : Fin (n+1)) : (∑ j : Fin (n+1),if i = j then (0:ℝ) else (n:ℝ)*b) =
      (n:ℝ)*((n:ℝ)*b) := by
    simp_rw [← ite_not (i = _)];rw [← sum_filter];have heq : (univ.filter fun j => ¬ i = j) = univ.erase i := by ext;simp [ne_comm]
    rw [heq,sum_const,card_erase_of_mem (mem_univ i)];simp
  simp_rw [row] at ht
  simp at ht
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [ht,mul_lt_mul_of_pos_left h (show 0 < (n:ℝ)*(n-1) by
    apply mul_pos <;> linarith)]

theorem thresholdLower (hr : 3 ≤ r) : 1-1/((r:ℝ)+1) ≤ threshold r := by
  obtain _|n := r
  · omega
  have hn : 2 ≤ n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  push_cast
  rw [add_assoc,show (1:ℝ)+1=2 by norm_num]
  by_contra! hh
  have hm : (n:ℝ)*threshold (n+1)-n+1 < 2/((n:ℝ)+2) := by
    rw [lt_div_iff₀ (by positivity)]
    have ht := (lt_sub_comm.mp hh)
    rw [div_lt_iff₀ (by positivity)] at ht
    nlinarith [mul_lt_mul_of_pos_left ht hp]
  obtain ⟨b,h1,h2⟩ := exists_between (max_lt hm (by positivity : (0:ℝ) < 2/((n:ℝ)+2)))
  obtain ⟨h3,h4⟩ := max_lt_iff.mp h1
  rw [lt_div_iff₀ (by positivity)] at h2
  have hb : b ∈ Set.Icc (0:ℝ) 1 := ⟨h4.le,by nlinarith⟩
  let T := diagonalTable (n+1) n b hb
  have he (i : Fin (n+1)) (x : Fin n) (j : Fin (n+1)) :
      avg T i x j = ((n:ℝ)-(1-b))/n := by simp [avg,T,diagonalTable,sum_sub_distrib]
  have hW : ((n:ℝ)-(1-b))/n ≤ W (n+1) n := by
    refine le_csSup (show BddAbove (values (n+1) n) from ⟨1,valuesBound _ _⟩)
      (Or.inr ⟨⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).mpr (by linarith [hb.2])⟩,
       T,fun i x j k _ _ => (he i x j).trans (he i x k).symm,
       fun i x j _ => (he i x j).ge,diagonalBad hn hb h2⟩)
  have h := (div_le_iff₀ hp).mp (hW.trans (W_le_threshold hr (by omega)))
  linarith

end
end
end Multipartite
