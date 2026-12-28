module
public import Threshold
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

theorem ratio_le (hr : 3 ≤ r) (n : ℕ) : ratio r n ≤ threshold r := by
  have h1 : Admissible r 1 := (admissible_iff hr _).mpr
    ⟨⟨zero_le_one,le_rfl⟩,fun k => (ratioBounds r k).2⟩
  exact le_csInf ⟨1,h1⟩ fun c hc => ((admissible_iff hr c).mp hc).2 n

theorem threshold_le (hr : 3 ≤ r) {c : ℝ} (h : ∀ n,ratio r n ≤ c) : threshold r ≤ c := by
  have hc : 0 ≤ c := (ratioBounds r 1).1.trans (h 1)
  have ha : Admissible r (min c 1) := (admissible_iff hr _).mpr
    ⟨⟨le_min hc zero_le_one,min_le_right _ _⟩,fun k => le_min (h k) (ratioBounds r k).2⟩
  exact (csInf_le (show BddBelow {c | Admissible r c} from ⟨0,fun _ hh => hh.1.1⟩)
    (show min c 1 ∈ {c | Admissible r c} from ha)).trans (min_le_left _ _)

theorem threshold_one (hr : 3 ≤ r) : threshold r ≤ 1 :=
  threshold_le hr fun k => (ratioBounds r k).2

theorem threshold_limsup (hr : 3 ≤ r) : threshold r = limsup (ratio r) atTop := by
  rw [limsup_eq]
  have h0 (c : ℝ) (h : ∀ᶠ n in atTop,ratio r n ≤ c) : 0 ≤ c := by
    obtain ⟨k,hk⟩ := h.exists
    exact (ratioBounds r k).1.trans hk
  apply le_antisymm
  · refine le_csInf ⟨1,Eventually.of_forall fun n => (ratioBounds r n).2⟩ ?_
    intro c h
    exact threshold_le hr (frequentBound (h0 c h) fun ε hε =>
      Eventually.mono h fun n hn => hn.trans (le_add_of_nonneg_right hε.le))
  · exact csInf_le ⟨0,fun c hc => h0 c hc⟩ (Eventually.of_forall (ratio_le hr))

theorem threshold_tail (hr : 3 ≤ r) (m : ℕ) :
    threshold r = sSup {x | ∃ n ≥ m,x = ratio r n} := by
  have hb : BddAbove {x | ∃ n ≥ m,x = ratio r n} := by
    refine ⟨1,?_⟩; rintro _ ⟨n,_,rfl⟩; exact (ratioBounds r n).2
  apply le_antisymm
  · apply threshold_le hr
    apply frequentBound ((ratioBounds r m).1.trans (le_csSup hb ⟨m,le_rfl,rfl⟩))
    intro ε hε
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (le_csSup hb ⟨n,hn,rfl⟩).trans (le_add_of_nonneg_right hε.le)
  · refine csSup_le ⟨ratio r m,m,le_rfl,rfl⟩ ?_
    rintro _ ⟨n,_,rfl⟩; exact ratio_le hr n

theorem gap_nonneg (hr : 3 ≤ r) (m : ℕ) : 0 ≤ gap r m := sub_nonneg.mpr (ratio_le hr m)
theorem gap_le (hr : 3 ≤ r) (m : ℕ) : gap r m ≤ E m := by
  have hb : BddAbove {x | ∃ k,3 ≤ k ∧ x = gap k m} := by
    refine ⟨1,?_⟩; rintro _ ⟨k,hk,rfl⟩
    exact (sub_le_self _ (ratioBounds k m).1).trans (threshold_one hk)
  exact le_csSup hb ⟨r,hr,rfl⟩

theorem E_le {c : ℝ} (h : ∀ r,3 ≤ r → gap r m ≤ c) : E m ≤ c := by
  refine csSup_le ⟨gap 3 m,3,le_rfl,rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩; exact h k hk

theorem scaledGap (r : ℕ) (hm : 2 ≤ m) :
    (m:ℝ)*gap r m = (m:ℝ)*threshold r-A r m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold gap ratio; rw [mul_sub,mul_div_cancel₀ _ hm'.ne']

theorem fixedConstant (C : ℝ) (hr : 3 ≤ r) (hm : 2 ≤ m) :
    (0 ≤ (m:ℝ)*threshold r-A r m ∧ (m:ℝ)*threshold r-A r m ≤ C) ↔
      ∀ n : ℕ,m ≤ n → (m:ℝ)/n*A r n-C ≤ A r m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  constructor
  · intro h n _
    have hi := mul_le_mul_of_nonneg_left (ratio_le hr n) hm'.le
    unfold ratio at hi
    rw [div_mul_eq_mul_div,mul_div_assoc]; linarith [h.2]
  · intro h
    refine ⟨by rw [← scaledGap r hm]; exact mul_nonneg hm'.le (gap_nonneg hr m),?_⟩
    rw [sub_le_iff_le_add,← le_div_iff₀' hm',threshold_tail hr m]
    refine csSup_le ⟨ratio r m,m,le_rfl,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    rw [le_div_iff₀' hm']
    have hh := h n hn
    rw [div_mul_eq_mul_div,mul_div_assoc] at hh
    unfold ratio; linarith

theorem conjectureEquivalence : UniformBoundedGap ↔ FiniteBoundedGap := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun r m n hr hm hn => (fixedConstant C hr hm).mp (h r m hr hm) n hn⟩
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun r m hr hm => (fixedConstant C hr hm).mpr fun n => h r m n hr hm⟩

theorem conjectureRate : UniformBoundedGap ↔ ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, 2 ≤ m → E m ≤ C/m := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,fun m hm => E_le fun r hr => ?_⟩
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [le_div_iff₀' hm',scaledGap r hm]; exact (h r m hr hm).2
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,fun r m hr hm => ?_⟩
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [← scaledGap r hm]
    exact ⟨mul_nonneg hm'.le (gap_nonneg hr m),(le_div_iff₀' hm').mp ((gap_le hr m).trans (h m hm))⟩

#print axioms threshold_limsup
#print axioms threshold_tail
#print axioms conjectureEquivalence
#print axioms conjectureRate
end
end
end Multipartite
