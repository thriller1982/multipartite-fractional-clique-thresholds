module
public import UniformRows
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def edgeCap (r : ℕ) (e t : ℝ) :=
  (r:ℝ)*(2/e)*(2*rowCap r e t)+(r:ℝ)^2*((r:ℝ)^2*(2/e))

theorem priceLower (hr : 3 ≤ r) (hn : 0 < n) {p e t : ℝ}
    (he : 0 < e) (he' : e < 1) (hL : (r:ℝ)*(1-p) ≤ 1-e)
    (ht : 0 < t) (ht' : t ≤ 1) (hslack : (r:ℝ)-1 ≤ (r:ℝ)*(p-2*t))
    (A : Certificate r n p) (b : Double r n) : -edgeCap r e t ≤ A.Y b := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases b with ⟨⟨⟨i,j⟩,h⟩,a,b⟩
  change i < j at h
  have h1 := negativeEdge hr hn A.X A.Y A.valid he he' hL A.floor i a j b h.ne
  have h2 := add_le_add (uniformRows hr hn he he' hL ht ht' hslack A i a)
    (uniformRows hr hn he he' hL ht ht' hslack A j b)
  rw [A.norm] at h1
  have h3 : -2*edgeCost A.Y i a j b ≤ edgeCap r e t := by
    refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) le_rfl).trans_eq ?_)
    unfold edgeCap
    field_simp;ring
  have h0 : 0 ≤ edgeCap r e t := by unfold edgeCap rowCap;positivity
  simp only [edgeCost,dite_eq_left h.ne,indexOfEdge,dite_eq_left h] at h3
  linarith

theorem priceUpper {p C : ℝ} (A : Certificate r n p)
    (hl : ∀ b,-C ≤ A.Y b) (b : Double r n) :
    |A.Y b| ≤ (Fintype.card (Pair r):ℝ)*C+C := by
  obtain ⟨x,h1,h2,h0⟩ := zeroThrough A b.1.val.1 b.2.1 b.1.val.2 b.2.2 b.1.property.ne
  let f := fun q : Pair r => A.Y (q,x q.val.1,x q.val.2)
  have h : ∑ q,f q = 0 := by
    simpa [f,wordPrice,incidence,Fintype.sum_prod_type,mul_ite,ite_and] using h0
  have hu := single_le_sum (s := univ) (f := fun q => f q + C)
    (fun q _ => by unfold f;linarith [hl (q,x q.val.1,x q.val.2)]) (mem_univ b.1)
  rw [sum_add_distrib,h,sum_const,card_univ,nsmul_eq_mul] at hu
  have he : f b.1 = A.Y b := by simp [f,h1,h2]
  rw [he] at hu
  have hc : 0 ≤ C := by
    by_contra! hh
    have hpos : 0 < ∑ q,f q := sum_pos (fun q _ => lt_of_lt_of_le (neg_pos.mpr hh) (hl _))
      ⟨b.1,mem_univ _⟩
    linarith
  exact abs_le.mpr ⟨by linarith [hl b,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Pair r))) hc],
    by linarith⟩

theorem boundedPrices (hr : 3 ≤ r) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ p : ℝ,p < threshold r →
      ∃ n : ℕ,0 < n ∧ ∃ A : Certificate r n p,∀ b,|A.Y b| ≤ C := by
  obtain ⟨e,t,q,he,he',ht,ht',hq,hq',hh⟩ := roomBelow hr
  have h0 : 0 ≤ edgeCap r e t := by unfold edgeCap rowCap;positivity
  refine ⟨(Fintype.card (Pair r):ℝ)*edgeCap r e t + edgeCap r e t,by positivity,fun p hp => ?_⟩
  have hmax := max_lt hp hq'
  obtain ⟨n,hn,⟨A⟩⟩ := normalizedBoundary hr (hq.le.trans (le_max_right p q)) hmax
  obtain ⟨hL,hslack⟩ := hh _ (le_max_right p q)
  let B : Certificate r n p := { A with
    floor := fun i a j h => (le_max_left p q).trans (A.floor i a j h) }
  exact ⟨n,hn,B,priceUpper A (priceLower hr hn he he' hL ht ht' hslack A)⟩

end Formula
end
end
end Multipartite
