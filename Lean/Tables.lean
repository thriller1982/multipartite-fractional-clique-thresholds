module
public import Gap
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

structure Table (r n : ℕ) where
  val : Fin r → Fin n → Fin r → Fin n → ℝ
  symm : ∀ i x j y, val i x j y = val j y i x
  bounds : ∀ i x j y, 0 ≤ val i x j y ∧ val i x j y ≤ 1

def avg (T : Table r n) (i : Fin r) (x : Fin n) (j : Fin r) :=
  (∑ y,T.val i x j y)/(n:ℝ)

def Regular (T : Table r n) := ∀ i x j k,i ≠ j → i ≠ k → avg T i x j = avg T i x k

def Representable (T : Table r n) :=
  ∃ w : Word r n → ℝ,(∀ t,0 ≤ w t) ∧ ∀ i x j y,i ≠ j →
    (∑ t : Word r n, if t i = x ∧ t j = y then w t else 0) = T.val i x j y

def values (r n : ℕ) : Set ℝ :=
  insert 0 {d | d ∈ Set.Icc (0:ℝ) 1 ∧ ∃ T : Table r n, Regular T ∧
    (∀ i x j,i ≠ j → d ≤ avg T i x j) ∧ ¬ Representable T}

def W (r n : ℕ) : ℝ := sSup (values r n)

def binary (G : Graph r n) : Table r n where
  val i x j y := if G.adj i x j y then 1 else 0
  symm i x j y := by rw [G.symm]
  bounds i x j y := by split <;> simp

theorem binary_iff (G : Graph r n) : Representable (binary G) ↔ Decomposes G := by
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,?_,?_⟩
    · intro t ht i j hij
      by_contra hne
      have hh := single_le_sum (s := univ)
        (f := fun a : Word r n => if a i = t i ∧ a j = t j then w a else 0)
        (fun a _ => by split; exact hw a; exact le_rfl) (mem_univ t)
      rw [he i _ j _ hij] at hh
      exact ht (le_antisymm (by simpa [binary,hne] using hh) (hw t))
    · intro i x j y h
      have hij : i ≠ j := by rintro rfl; rw [G.within] at h; contradiction
      rw [he i x j y hij]; simp [binary,h]
  · rintro ⟨w,hw,hc,he⟩
    refine ⟨w,hw,?_⟩
    intro i x j y hij
    by_cases h : G.adj i x j y = true
    · rw [he i x j y h]; simp [binary,h]
    simp only [binary,ite_eq_right h]
    apply sum_eq_zero
    intro t _
    split
    next ht =>
      by_contra hn
      have hh := hc t hn i j hij
      rw [ht.1,ht.2] at hh
      exact h hh
    exact rfl

theorem binary_avg (G : Graph r n) (i x j) : avg (binary G) i x j = (deg G i x j : ℝ)/n := by
  simp [avg,binary,deg]

theorem valuesBound (r n : ℕ) : ∀ d ∈ values r n, d ≤ 1 := by
  rintro d (h|h)
  · exact h.le.trans zero_le_one
  · exact h.1.2

theorem W_bounds (r n : ℕ) : 0 ≤ W r n ∧ W r n ≤ 1 := by
  have h : (0:ℝ) ∈ values r n := Set.mem_insert _ _
  exact ⟨le_csSup ⟨1,fun d hd => valuesBound r n d hd⟩ h,csSup_le ⟨_,h⟩ (valuesBound r n)⟩

theorem ratio_le_W (r n : ℕ) : ratio r n ≤ W r n := by
  rcases A_cases r n with hz|⟨_,G,hb,hf,hd⟩
  · simpa [ratio,hz] using (W_bounds r n).1
  refine le_csSup (show BddAbove (values r n) from ⟨1,valuesBound r n⟩) (Or.inr
    ⟨ratioBounds r n,binary G,?_,?_,fun h => hd ((binary_iff G).mp h)⟩)
  · intro i x j k hij hik; rw [binary_avg,binary_avg,hb i x j k hij hik]
  · intro i x j hij; rw [binary_avg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf i x j hij) (Nat.cast_nonneg _)

#print axioms binary_iff
#print axioms ratio_le_W
end
end
end Multipartite
