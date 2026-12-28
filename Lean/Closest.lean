module
public import DenseSample
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Continuity
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Transfer

abbrev Mass (r n : ℕ) := Word r n → ℝ
def pair (w : Mass r n) (i : Fin r) (x : Fin n) (j : Fin r) (y : Fin n) :=
  ∑ t : Word r n,if t i = x ∧ t j = y then w t else 0

def Fits (A : Table r n) (δ : ℝ) (w : Mass r n) :=
  (∀ t,0 ≤ w t) ∧ ∀ i x j y,i ≠ j → |pair w i x j y-A.val i x j y| ≤ δ*A.val i x j y

theorem cap {A : Table r n} {δ : ℝ} {w : Mass r n} (hr : 3 ≤ r) (hδ : δ ≤ 1)
    (h : Fits A δ w) (t : Word r n) : w t ≤ 2 := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j,Fin.ext_iff]
  have hb := (abs_le.mp (h.2 i (t i) j (t j) hij)).2
  have hl : w t ≤ pair w i (t i) j (t j) := by
    have hp := single_le_sum (s := univ)
      (f := fun u : Word r n => if u i = t i ∧ u j = t j then w u else 0)
      (fun u _ => by split;exact h.1 u;exact le_rfl) (mem_univ t)
    simpa [pair] using hp
  have hv := A.bounds i (t i) j (t j)
  linarith [mul_le_mul_of_nonneg_right hδ hv.1]

def candidates (A : Table r n) : Set (ℝ × Mass r n) :=
  Set.Icc (0,0) (1,fun _ => 2) ∩
    {z | ∀ i x j y,i ≠ j → |pair z.2 i x j y-A.val i x j y| ≤ z.1*A.val i x j y}

theorem compactCandidates (A : Table r n) : IsCompact (candidates A) := by
  apply IsCompact.inter_right isCompact_Icc
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun i => isClosed_iInter (fun x => isClosed_iInter
    (fun j => isClosed_iInter (fun y => isClosed_iInter fun _ => ?_))))
  have h : Continuous (fun z : ℝ × Mass r n => pair z.2 i x j y) := by
    unfold pair
    apply continuous_finsetSum
    intro t _
    by_cases ht : t i = x ∧ t j = y
    · simp only [ite_eq_left ht];exact (continuous_apply t).comp continuous_snd
    · simp only [ite_eq_right ht];exact continuous_const
  exact isClosed_le ((h.sub continuous_const).abs) (continuous_fst.mul continuous_const)

theorem closest (hr : 3 ≤ r) (A : Table r n) :
    ∃ δ : ℝ, ∃ w : Mass r n, δ ∈ Set.Icc (0:ℝ) 1 ∧ Fits A δ w ∧
      ∀ θ : ℝ,∀ v : Mass r n,0 ≤ θ → Fits A θ v → δ ≤ θ := by
  have h0 : ((1,0) : ℝ × Mass r n) ∈ candidates A := by
    refine ⟨⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,fun _ => by change (0:ℝ) ≤ 2;norm_num⟩⟩,?_⟩
    intro i x j y _
    simp [pair,abs_of_nonneg (A.bounds i x j y).1]
  obtain ⟨⟨δ,w⟩,h,hmin⟩ := (compactCandidates A).exists_isMinOn
    (show (candidates A).Nonempty from ⟨_,h0⟩) continuous_fst.continuousOn
  have hδ : δ ≤ 1 := h.1.2.1
  refine ⟨δ,w,⟨h.1.1.1,hδ⟩,⟨h.1.1.2,h.2⟩,?_⟩
  intro θ v hθ hv
  rcases le_total θ 1 with h1|h1
  · exact hmin (show (θ,v) ∈ candidates A from ⟨⟨⟨hθ,hv.1⟩,⟨h1,cap hr h1 hv⟩⟩,hv.2⟩)
  exact hδ.trans h1

theorem pairSum (w : Mass r n) (i x j) :
    ∑ y,pair w i x j y = ∑ t,if t i = x then w t else 0 := by
  unfold pair
  rw [sum_comm]
  simp [ite_and]

def Approximates (A X : Table r n) (η : ℝ) := ∃ v : Mass r n, (∀ t,0 ≤ v t) ∧
    ∀ i x j y,i ≠ j → |pair v i x j y-X.val i x j y| ≤ 70*η*A.val i x j y

def Interior (A X : Table r n) (η : ℝ) := Regular X ∧ ∀ i x j y,i ≠ j →
    (1-300*η)*A.val i x j y ≤ X.val i x j y ∧
    X.val i x j y ≤ (1-100*η)*A.val i x j y

theorem contract (hr : 3 ≤ r) {A : Table r n} (ha : Regular A)
    {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/2000)
    (h : ∀ X : Table r n, Interior A X η → Approximates A X η) :
    Representable A := by
  obtain ⟨δ,w,hδ,hw,hmin⟩ := closest hr A
  rcases hδ.1.eq_or_lt with hz|hp
  · refine ⟨w,hw.1,?_⟩
    intro i x j y hij
    have h0 := hw.2 i x j y hij
    rw [← hz,zero_mul,abs_nonpos_iff,sub_eq_zero] at h0
    exact h0
  let a := 1-200*η
  let b := 100*η/δ
  have h1 : 0 < a := by unfold a;linarith
  have h2 : 0 < b := by unfold b;positivity
  have h3 : b*δ = 100*η := by unfold b;field_simp
  let u i x j y := (a+b)*A.val i x j y - b*pair w i x j y
  have room (i x j y) (hij : i ≠ j) :
      (1-300*η)*A.val i x j y ≤ u i x j y ∧
      u i x j y ≤ (1-100*η)*A.val i x j y := by
    have hs := mul_le_mul_of_nonneg_left (hw.2 i x j y hij) h2.le
    rw [← mul_assoc,h3,← abs_of_pos h2,← abs_mul] at hs
    have hl := abs_le.mp hs
    unfold u a
    constructor <;> linarith
  let X : Table r n := {
    val := fun i x j y => if i = j then 0 else u i x j y
    symm := by
      intro i x j y
      by_cases e : i = j
      · simp [e]
      simp only [ite_eq_right e,ite_eq_right (Ne.symm e),u,A.symm i x j y,pair,and_comm]
    bounds := by
      intro i x j y
      split
      · simp
      next hij =>
        have h4 := room i x j y hij
        have h5 := A.bounds i x j y
        exact ⟨(mul_nonneg (by linarith) h5.1).trans h4.1,
          h4.2.trans ((mul_le_of_le_one_left h5.1 (by linarith)).trans h5.2)⟩ }
  have hx : Interior A X η := by
    refine ⟨?_,fun i x j y hij => by simpa only [X,ite_eq_right hij] using room i x j y hij⟩
    intro i x j k hij hik
    have ht := ha i x j k hij hik
    unfold avg at ht ⊢
    simp only [X,ite_eq_right hij,ite_eq_right hik,u,sum_sub_distrib,← mul_sum,pairSum,
      sub_div,mul_div_assoc]
    rw [ht]
  obtain ⟨v,hv,hv'⟩ := h X hx
  let z : Mass r n := fun t => (a+b)⁻¹*(v t+b*w t)
  have hab := add_pos h1 h2
  have hf : Fits A (70*η/(a+b)) z := by
    refine ⟨fun t => mul_nonneg (inv_nonneg.mpr hab.le)
      (add_nonneg (hv t) (mul_nonneg h2.le (hw.1 t))),?_⟩
    intro i x j y hij
    have pe : pair z i x j y = (a+b)⁻¹*(pair v i x j y+b*pair w i x j y) := by
      unfold pair
      rw [mul_sum,← sum_add_distrib,mul_sum]
      apply sum_congr rfl;intro t _
      unfold z;split <;> simp
    have he := hv' i x j y hij
    simp only [X,ite_eq_right hij,u] at he
    rw [pe,show (a+b)⁻¹*(pair v i x j y+b*pair w i x j y)-A.val i x j y =
      (a+b)⁻¹*(pair v i x j y-((a+b)*A.val i x j y-b*pair w i x j y)) by field_simp;ring,
      abs_mul,abs_of_pos (inv_pos.mpr hab),div_eq_inv_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hab.le)
  have ht := (le_div_iff₀ hab).mp (hmin _ _ (by positivity) hf)
  nlinarith [mul_pos hp h1]

end Transfer
end
end
end Multipartite
