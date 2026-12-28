module
public import ZeroTable
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def blend (T U : Table r n) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : Table r n where
  val i x j y := (1-s)*T.val i x j y + s*U.val i x j y
  symm i x j y := by rw [T.symm,U.symm]
  bounds i x j y := by
    have hp := sub_nonneg.mpr hs.2
    obtain ⟨ha,hb⟩ := T.bounds i x j y
    obtain ⟨hc,hd⟩ := U.bounds i x j y
    exact ⟨add_nonneg (mul_nonneg hp ha) (mul_nonneg hs.1 hc),
      by linarith [mul_le_mul_of_nonneg_left hb hp,mul_le_mul_of_nonneg_left hd hs.1]⟩

theorem blendAvg (T U : Table r n) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i x j) :
    avg (blend T U s hs) i x j = (1-s)*avg T i x j+s*avg U i x j := by
  simp only [avg,blend,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem badAbove (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (hw : t ≤ W r n-1/(n:ℝ)) :
    ∃ T : Table r n,Regular T ∧ ¬Representable T ∧
      ∀ i x j,i ≠ j → t+1/(2*n:ℝ) ≤ avg T i x j ∧ avg T i x j ≤ 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : t+1/(2*n:ℝ) < W r n := by
    rw [show 1/(2*n:ℝ) = (1/(n:ℝ))/2 by ring]
    linarith [one_div_pos.mpr hp]
  obtain ⟨d,hd,he⟩ := exists_lt_of_lt_csSup (show (values r n).Nonempty from
    ⟨0,Set.mem_insert _ _⟩) h
  rcases hd with hd|⟨_,T,hT,hf,hh⟩
  · have : d = 0 := hd
    linarith [show 0 < 1/(2*n:ℝ) by positivity]
  refine ⟨T,hT,hh,fun i x j hij => ⟨he.le.trans (hf i x j hij),?_⟩⟩
  apply (div_le_one hp).mpr
  simpa using (sum_le_sum (s := univ) (fun y _ => (T.bounds i x j y).2))

theorem tightPrice (hr : 3 ≤ r) (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (hw : t ≤ W r n-1/(n:ℝ)) :
    ∃ (T : Table r n) (c : Double r n → ℝ),Regular T ∧
      (∀ i x j,i ≠ j → t ≤ avg T i x j) ∧ (∀ a,0 ≤ wordPrice c a) ∧
      0 < ∑ b,c b ∧ (∑ b,c b*entry T b) ≤ -(∑ b,c b)/(2*n*D r n:ℝ) := by
  obtain ⟨T,hT,hb,ha⟩ := badAbove hn ht hw
  obtain ⟨c,hc,he,hz⟩ := trim hb hr univ
  choose z h1 h2 using fun b => hz b (mem_univ _)
  let U := zeroTable z h1
  have hu := zeroRegular z h1
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let s := 1/(2*n:ℝ)
  have hs : s ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold s;positivity,(div_le_one (by positivity)).mpr ?_⟩
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hm : 0 < ∑ b,c b := by
    have hh : ∃ a,0 < wordPrice c a := by
      by_contra! hn'
      obtain ⟨w,hf⟩ := signedJ hr hn hT
      have eq : (∑ u : J r n,w u * wordPrice c u.val) = ∑ b,c b*entry T b := by
        simp only [wordPrice,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        unfold entry
        rw [← hf _ _ _ _ b.1.property.ne]
        unfold marginalJ
        rw [mul_sum]
        exact sum_congr rfl fun u _ => by simp [incidence,mul_ite,mul_comm]
      have h0 := sum_eq_zero (s := univ) (f := fun u : J r n => w u * wordPrice c u.val)
        fun u _ => by rw [le_antisymm (hn' _) (hc _),mul_zero]
      exact he.ne (eq.symm.trans h0)
    have hh' := sum_pos' (s := univ) (fun a _ => hc a) (by simpa using hh)
    rw [priceMass hr hn] at hh'
    exact pos_of_mul_pos_left hh' (by positivity)
  refine ⟨blend T U s hs,c,?_,?_,hc,hm,?_⟩
  · intro i x j k hij hik
    rw [blendAvg,blendAvg,hT i x j k hij hik,hu i x j k hij hik]
  · intro i x j hij
    rw [blendAvg]
    have hu' : 0 ≤ avg U i x j :=
      div_nonneg (sum_nonneg fun y _ => (U.bounds i x j y).1) hp.le
    have hlo : t+s ≤ avg T i x j := (ha i x j hij).1
    linarith [mul_nonneg hs.1 hu',mul_le_mul_of_nonneg_left (ha i x j hij).2 hs.1]
  have hB (b : Double r n) : c b * entry (blend T U s hs) b =
      (1-s)*(c b*entry T b)+s*(c b*entry U b) := by unfold entry blend;simp;ring
  simp_rw [hB]
  rw [sum_add_distrib,← mul_sum,← mul_sum,priceZero z h1 c h2]
  refine le_trans (add_le_add_left (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) he.le) _) ?_
  unfold s
  rw [zero_add]
  exact le_of_eq (by ring)

end Formula
end
end
end Multipartite
