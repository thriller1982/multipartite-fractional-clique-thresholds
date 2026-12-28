module
public import Profile
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Gram
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

def positive (A : Matrix ι ι ℝ) := ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x
def strict (A : Matrix ι ι ℝ) := ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x

omit [DecidableEq ι] in
theorem remove (hs : Aᵀ = A) (ha : positive A) (u : ι → ℝ)
    (hu : 0 < u ⬝ᵥ A *ᵥ u) :
    positive (A - (u ⬝ᵥ A *ᵥ u)⁻¹ • vecMulVec (A *ᵥ u) (A *ᵥ u)) := by
  intro x
  let v := A *ᵥ u
  let a := u ⬝ᵥ v
  let b := x ⬝ᵥ v
  have h := ha (x - (b/a) • u)
  have hxu : u ⬝ᵥ A *ᵥ x = b := by rw [← dotProduct_transpose_mulVec,hs]
  rw [mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,dotProduct_sub,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,hxu] at h
  simp only [smul_eq_mul] at h
  change 0 ≤ x ⬝ᵥ A *ᵥ x - b/a*b - b/a*(b-b/a*a) at h
  have ha' : a ≠ 0 := hu.ne'
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have hv : vecMulVec v v *ᵥ x = b • v := by
    ext i
    simp [mulVec,dotProduct,b,vecMulVec,Finset.sum_mul]
    exact sum_congr rfl fun j _ => by ring
  change 0 ≤ x ⬝ᵥ A *ᵥ x - a⁻¹*(x ⬝ᵥ vecMulVec v v *ᵥ x)
  rw [hv,dotProduct_smul,smul_eq_mul]
  change 0 ≤ x ⬝ᵥ A *ᵥ x - a⁻¹*(b*b)
  rw [div_mul_cancel₀ _ ha',sub_self,mul_zero,sub_zero] at h
  convert h using 2; ring

omit [DecidableEq ι] in
theorem traceRank (u : ι → ℝ) :
    trace (vecMulVec u u * B) = u ⬝ᵥ B *ᵥ u := by
  rw [vecMulVec_mul,trace_vecMulVec,dotProduct_mulVec,dotProduct_comm]

theorem tracePositive (hs : Aᵀ = A) (ha : positive A) (hb : positive B) :
    0 ≤ trace (A * B) := by
  suffices ∀ s : Finset ι, ∀ M : Matrix ι ι ℝ, Mᵀ = M → positive M →
      (∀ i, i ∉ s → ∀ j, M i j = 0) → 0 ≤ trace (M * B) from
    this univ A hs ha (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro M hM hp hz
    have sym (i j : ι) : M j i = M i j := congrArg (fun N : Matrix ι ι ℝ => N i j) hM
    by_cases he : ∃ i, 0 < M i i
    · obtain ⟨i,hi⟩ := he
      have hi' : i ∈ s := by by_contra hn;exact hi.ne' (hz i hn i)
      let v := M.col i
      let C := M - (M i i)⁻¹ • vecMulVec v v
      have hc : positive C := by
        have h := remove hM hp (Pi.single i 1) (by simpa [mulVec_single_one,col] using hi)
        simpa [mulVec_single_one,C,v,col] using h
      have cs : Cᵀ = C := by
        ext a b
        simp [C,vecMulVec,sym a b,mul_comm]
      have cz (a : ι) (h : a ∉ s.erase i) (b : ι) : C a b = 0 := by
        by_cases hi'' : a = i
        · subst a
          simp [C,v,col,vecMulVec,show M b i = M i b from sym i b,hi.ne']
        have h' : a ∉ s := fun h' => h (mem_erase.mpr ⟨hi'',h'⟩)
        simp [C,v,col,vecMulVec,hz a h']
      have hint := ih _ (erase_ssubset hi') C cs hc cz
      unfold C at hint
      rw [sub_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul,traceRank] at hint
      exact (mul_nonneg (inv_nonneg.mpr hi.le) (hb v)).trans (sub_nonneg.mp hint)
    · push Not at he
      have hzero : M = 0 := by
        ext i j
        have h1 := hp (Pi.single i 1 + Pi.single j 1)
        have h2 := hp (Pi.single i 1 - Pi.single j 1)
        simp only [mulVec_add,mulVec_sub,mulVec_single_one,add_dotProduct,sub_dotProduct,
          single_dotProduct,Pi.add_apply,Pi.sub_apply,col_apply,one_mul] at h1 h2
        change M i j = 0
        linarith [he i,he j,sym i j]
      simp [hzero]

omit [DecidableEq ι] in
theorem strictPositive (h : strict A) : positive A := by
  intro x
  by_cases hz : x = 0
  · simp [hz]
  exact (h x hz).le

theorem determinant (h : strict A) : IsUnit A.det := by
  apply (isUnit_iff_isUnit_det A).mp
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  by_contra hne
  have hp := h (x-y) (sub_ne_zero.mpr hne)
  simp [mulVec_sub,he] at hp

theorem inversePositive (h : strict A) : positive A⁻¹ := by
  intro x
  have hy := strictPositive h (A⁻¹ *ᵥ x)
  rw [mulVec_mulVec,mul_nonsing_inv A (determinant h),one_mulVec,dotProduct_comm] at hy
  exact hy

theorem traceUpper (hs : Aᵀ = A) (ha : strict A) {q : ℝ}
    (hb : ∀ x, x ⬝ᵥ B *ᵥ x ≤ q * (x ⬝ᵥ A *ᵥ x)) :
    trace (A⁻¹ * B) ≤ q * Fintype.card ι := by
  have hp : positive (q • A - B) := by
    intro x
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_nonneg.mpr (hb x)
  have ht := tracePositive (by rw [transpose_nonsing_inv,hs] : A⁻¹ᵀ = A⁻¹)
    (inversePositive ha) hp
  rw [mul_sub,mul_smul_comm,nonsing_inv_mul A (determinant ha),trace_sub,trace_smul,
    trace_one,smul_eq_mul] at ht
  exact sub_nonneg.mp ht

theorem traceLower (hs : Aᵀ = A) (ha : strict A) (hb : positive B)
    {x : ι → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ B *ᵥ x ≤ trace (A⁻¹ * B) * (x ⬝ᵥ A *ᵥ x) := by
  have hi : A⁻¹ᵀ = A⁻¹ := by rw [transpose_nonsing_inv,hs]
  have h1 : A⁻¹ *ᵥ A *ᵥ x = x := by
    rw [mulVec_mulVec,nonsing_inv_mul A (determinant ha),one_mulVec]
  have h2 : (A *ᵥ x) ⬝ᵥ A⁻¹ *ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ x := by rw [h1,dotProduct_comm]
  have hp := remove hi (inversePositive ha) (A *ᵥ x) (by rw [h2]; exact ha x hx)
  rw [h2,h1] at hp
  have ht := tracePositive (by
    rw [transpose_sub,hi,transpose_smul,transpose_vecMulVec]) hp hb
  rw [sub_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul,traceRank] at ht
  exact (inv_mul_le_iff₀ (ha x hx)).mp (sub_nonneg.mp ht) |>.trans_eq (mul_comm _ _)

end Gram
end
end
end Multipartite
