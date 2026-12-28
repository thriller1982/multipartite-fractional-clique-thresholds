module
public import Cone
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula

def wordPrice (c : Double r n → ℝ) (a : Word r n) := ∑ b,c b * incidence a b

theorem incidenceFixed (hr : 3 ≤ r) (b : Double r n) :
    proj (fun a => incidence a b) = fun a => incidence a b := by
  apply projFix hr b.1
  intro a v hv
  have h := (mem_filter.mp hv).2
  simp only [incidence,h _ (by simp [positions] : b.1.val.1 ∈ positions b.1),
    h _ (by simp [positions] : b.1.val.2 ∈ positions b.1)]

theorem priceFixed (hr : 3 ≤ r) (c : Double r n → ℝ) : proj (wordPrice c) = wordPrice c := by
  have hh (w : Word r n → ℝ) : ∑ a,proj (wordPrice c) a * w a = ∑ a,wordPrice c a * w a := by
    rw [projSymm]
    simp only [wordPrice,sum_mul,mul_assoc]
    rw [sum_comm,sum_comm (s := (univ : Finset (Word r n))) (t := (univ : Finset (Double r n)))]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sum,← mul_sum,← projSymm (fun a => incidence a b),incidenceFixed hr]
  funext a
  simpa [Pi.single_apply] using hh (Pi.single a 1)

theorem inc01 (a : Word r n) (b : Double r n) : incidence a b = 0 ∨ incidence a b = 1 := by
  unfold incidence
  split <;> simp

theorem hit (b : Double r n) : ∃ a : Word r n,incidence a b = 1 := by
  refine ⟨fun i => if i = b.1.val.1 then b.2.1 else b.2.2,?_⟩
  simp [incidence,b.1.property.ne']

theorem trim {T : Table r n} (ht : ¬ Representable T) (hr : 3 ≤ r) (S : Finset (Double r n)) :
    ∃ c : Double r n → ℝ, (∀ a,0 ≤ wordPrice c a) ∧ ∑ b,c b * entry T b < 0 ∧
      ∀ b ∈ S,∃ a,incidence a b = 1 ∧ wordPrice c a = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c,hc,he⟩ := wordSeparation hr ht
    exact ⟨c,fun a => (hc a).le,he,by simp⟩
  | @insert b S _ ih =>
    obtain ⟨c,hc,he,hS⟩ := ih
    let A := univ.filter fun a => incidence a b = 1
    obtain ⟨a,ha⟩ := hit b
    obtain ⟨v,hv,hm⟩ := exists_min_image A (wordPrice c) ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    let d := wordPrice c v
    let y := fun e => c e - if e = b then d else 0
    have hy (x) : wordPrice y x = wordPrice c x - d * incidence x b := by
      simp [wordPrice,y,sub_mul,sum_sub_distrib,ite_mul]
    have hp (x) : 0 ≤ wordPrice y x := by
      rw [hy]
      rcases inc01 x b with h|h
      · simpa [h] using hc x
      rw [h,mul_one]
      exact sub_nonneg.mpr (hm x (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine ⟨y,hp,?_,?_⟩
    · have hn : 0 ≤ d * entry T b := mul_nonneg (hc v) (T.bounds _ _ _ _).1
      simp only [y,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
      linarith
    intro e h
    rcases mem_insert.mp h with h|h
    · subst e
      have hx := (mem_filter.mp hv).2
      exact ⟨v,hx,by rw [hy,hx,mul_one];exact sub_self _⟩
    obtain ⟨x,hx,he'⟩ := hS e h
    refine ⟨x,hx,le_antisymm ?_ (hp x)⟩
    rw [hy,he']
    exact sub_nonpos.mpr (mul_nonneg (hc v) (by rcases inc01 x b with h|h <;> simp [h]))

end Formula
end
end
end Multipartite
