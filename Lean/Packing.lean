module
public import Signs
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Signs
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]
def cost (d : ℝ) (y : κ → ℕ) := ∑ i,d*y i

theorem geom {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ j ∈ range n,exp (-(d*j)) ≤ exp (2*exp (-d)) := by
  let q := exp (-d)
  have hp : 0 < q := exp_pos _
  have hq : q ≤ 1/2 := by
    unfold q;rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp d]
  have he (j : ℕ) : exp (-(d*j)) = q^j := by
    unfold q;rw [← exp_natCast_mul];congr 1;ring
  simp_rw [he]
  have h : ∑ j ∈ range n,q^j ≤ 1+2*q := by
    induction n with
    | zero => simp;linarith
    | succ n ih =>
      rw [sum_range_succ',show (fun k => q^(k+1)) = fun k => q*q^k by
        funext k;rw [pow_succ,mul_comm],← mul_sum,pow_zero]
      nlinarith [mul_le_mul_of_nonneg_left ih hp.le]
  exact h.trans (by linarith [add_one_le_exp (2*q)])

theorem partition {d : ℝ} (hd : 1 ≤ d) (s : Finset (κ → ℕ)) :
    ∑ y ∈ s,exp (-cost d y) ≤ exp (Fintype.card κ * (2*exp (-d))) := by
  let n := 1+s.sup (fun y => univ.sup y)
  have hs : s ⊆ Fintype.piFinset (fun _ : κ => range n) := by
    intro y hy
    apply Fintype.mem_piFinset.mpr
    intro j
    have h1 := le_sup (f := y) (mem_univ j)
    have h2 := le_sup (f := fun z => univ.sup z) hy
    apply mem_range.mpr;unfold n;omega
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (exp_pos _).le)).trans ?_
  simp only [cost,← sum_neg_distrib,exp_sum]
  rw [sum_prod_piFinset (range n) (fun _ : κ => fun j => exp (-(d*j))),
    prod_const,card_univ,exp_natCast_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (geom hd n) _

def corr (s t : ι → Bool) := total (fun i => bit (s i)) t

theorem packed (Y : (ι → Bool) → κ → ℕ) {d : ℝ} (hd : 1 ≤ d)
    (c : (κ → ℕ) → ι → Bool) :
    ∑ s : ι → Bool, exp (corr (c (Y s)) s /2 - (Fintype.card ι:ℝ)/8 -
      Fintype.card κ*(2*exp (-d)) - cost d (Y s)) ≤ volume ι := by
  let a := (Fintype.card ι:ℝ)/8
  let b := (Fintype.card κ:ℝ)*(2*exp (-d))
  let f (s : ι → Bool) (y : κ → ℕ) := exp (corr (c y) s/2-a-b-cost d y)
  let S := univ.image Y
  have h (s) : f s (Y s) ≤ ∑ y ∈ S,f s y :=
    single_le_sum (f := f s) (fun _ _ => (exp_pos _).le) (mem_image_of_mem Y (mem_univ s))
  have ht (y) : ∑ s,f s y ≤ volume ι * exp (-b)*exp (-cost d y) := by
    have he (s) : f s y = exp (1/2*corr (c y) s)*exp (-a-b-cost d y) := by
      unfold f;rw [← exp_add];congr 1;ring
    simp_rw [he,← sum_mul]
    have hh := mgf (fun i => bit (c y i)) (1/2)
    have h1 (i) : bit (c y i)^2 = 1 := by unfold bit;split <;> norm_num
    simp_rw [h1,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
    rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
    unfold a;congr 2;ring
  refine (sum_le_sum (s := univ) fun s _ => h s).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun y _ => ht y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (partition hd S)
    (mul_nonneg (volumePos ι).le (exp_pos _).le)).trans_eq ?_
  change volume ι * exp (-b) * exp b = _
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem collision [Nonempty ι] (X : κ → ι → ℝ) (hv : ∀ j,∑ i,X j i ^2 ≤ 1)
    {d : ℝ} (hd : 1 ≤ d) (hb : (Fintype.card κ:ℝ)*(2*exp (-d)) ≤ (Fintype.card ι:ℝ)/32) :
    ∃ s t : ι → Bool, 4*(univ.filter (fun i => s i ≠ t i)).card > Fintype.card ι ∧
      ∀ j, |total (X j) s-total (X j) t| ≤ 8*d := by
  let Y (s : ι → Bool) (j) := code d (total (X j) s)
  have hex (y : κ → ℕ) : ∃ t,∀ s,Y s = y → Y t = y := by
    by_cases h : ∃ t,Y t = y
    · obtain ⟨t,ht⟩ := h;exact ⟨t,fun _ _ => ht⟩
    · exact ⟨fun _ => true,fun s hs => (h ⟨s,hs⟩).elim⟩
  choose c hc using hex
  let a := (Fintype.card ι:ℝ)
  let b := (Fintype.card κ:ℝ)*(2*exp (-d))
  have hcost : ∑ s,cost d (Y s) ≤ volume ι * b := by
    unfold cost Y
    rw [sum_comm]
    refine (sum_le_sum fun j _ => codeMean hd (X j) (hv j)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul];unfold b;ring
  have hfar : ∃ s,corr (c (Y s)) s < a/2 := by
    by_contra! h
    have h1 (s) : a/8-b+1-cost d (Y s) ≤
        exp (corr (c (Y s)) s/2-a/8-b-cost d (Y s)) := by
      exact le_trans (by linarith [h s]) (add_one_le_exp _)
    have ht := (sum_le_sum (s := univ) fun s _ => h1 s).trans (packed Y hd c)
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at ht
    change volume ι * _ - _ ≤ _ at ht
    have ha : 0 < a := by unfold a;exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
    change b ≤ a/32 at hb
    linarith [mul_pos (volumePos ι) ha,mul_le_mul_of_nonneg_left hb (volumePos ι).le]
  obtain ⟨s,hs⟩ := hfar
  let t := c (Y s)
  refine ⟨s,t,?_,fun j => close (by linarith : 0 < d)
    (congrFun (hc (Y s) s rfl).symm j)⟩
  have he (i) : bit (t i) * bit (s i) = 1 - 2*(if s i ≠ t i then (1:ℝ) else 0) := by
    cases h : s i <;> cases g : t i <;> norm_num [bit]
  change (∑ i,bit (t i)*bit (s i)) < (Fintype.card ι:ℝ)/2 at hs
  simp_rw [he] at hs
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul] at hs
  exact_mod_cast (show (Fintype.card ι:ℝ) < 4*((univ.filter fun i => s i ≠ t i).card:ℝ)
    by linarith)

end Signs
end
end
end Multipartite
