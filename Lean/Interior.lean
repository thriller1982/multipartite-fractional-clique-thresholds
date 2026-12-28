module
public import Definite
namespace Multipartite
open Finset Filter Classical
@[expose] public section
noncomputable section
variable {r n m : ℕ}

namespace Formula
open MvPolynomial Matrix

theorem avgConst (I : Finset (Fin r)) (a : Word r n) (c : ℝ) :
    eval (fun _ => c) (average I a) = c := by
  let S := univ.filter fun t : Word r n => ∀ i ∈ I, t i = a i
  have hp : 0 < (S.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨a,by simp [S]⟩)
  change eval _ (C (S.card:ℝ)⁻¹ * ∑ t ∈ S,X t) = c
  simp only [map_mul,eval_C,map_sum,eval_X,sum_const,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hp.ne' _

theorem pairIdentity (hr : 3 ≤ r) :
    (r.choose 2 : ℝ) + ((r-1).choose 2 : ℝ) = ((r-2 : ℕ) : ℝ)*r + 1 := by
  induction r,hr using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ d hd ih =>
    have h : d+1-1 = d := by omega
    have h' : d+1-2 = d-1 := by omega
    rw [h,h',Nat.choose_succ_succ]
    have he : d.choose 2 = d-1 + (d-1).choose 2 := by
      simpa [Nat.sub_add_cancel (show 1 ≤ d by omega)] using Nat.choose_succ_succ (d-1) 1
    have he' : (d.choose 2:ℝ) = ((d-1 : ℕ):ℝ) + ((d-1).choose 2:ℝ) := by exact_mod_cast he
    simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_sub (by omega : 1 ≤ d)] at he' ⊢
    rw [Nat.cast_sub (by omega : 2 ≤ d)] at ih
    push_cast at *
    linarith

theorem projConst (hr : 3 ≤ r) (a : Word r n) (c : ℝ) :
    eval (fun _ => c) (project a) = c := by
  simp only [project,map_add,map_sub,map_sum,map_mul,eval_C,avgConst,sum_const,
    card_univ,cardPair,Fintype.card_fin,nsmul_eq_mul]
  linear_combination c * pairIdentity hr

theorem flatCenter (hr : 3 ≤ r) (a : Word r n) :
    eval (fun _ => (N r n : ℝ)⁻¹) (flatten a) = (N r n : ℝ)⁻¹ := by
  simp [flatten,projConst hr]

theorem monExists (r : ℕ) (hn : 0 < n) : Nonempty (Mon r n) := by
  let j : J r n := ⟨fun _ => ⟨0,hn⟩,by simp⟩
  refine ⟨fun i => if i = j then ⟨k r n,by omega⟩ else 0,?_⟩
  simp [apply_ite Fin.val]

theorem someH (hr : 3 ≤ r) (hn : 0 < n) :
    ∃ x : Mon r n → ℝ, x ≠ 0 ∧ 0 < x ⬝ᵥ (H r n) *ᵥ x := by
  obtain ⟨a⟩ := monExists r hn
  let x : Mon r n → ℝ := Pi.single a 1
  have h : x ≠ 0 := by
    intro he
    have := congrFun he a
    simp [x] at this
  refine ⟨x,h,?_⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  have hp : 0 < (N r n:ℝ) := by unfold N;positivity
  have hs : Urn.simplex (fun _ : Word r n => (N r n : ℝ)⁻¹) := by
    refine ⟨fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,cardWord,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  unfold H
  rw [quadratic,← cardWord]
  refine Urn.strictMoment _ (fun z _ => by rw [map_pow];exact sq_nonneg _) hs ?_
  simp [testPoly,x,Pi.single_apply,ite_smul,mon,flatCenter hr]
  exact pow_pos (prod_pos fun i _ => pow_pos hp _) _

theorem profileInterior (hr : 3 ≤ r) (hn : 0 < n) (t : ℝ) :
    0 < profile r n t ∧ profile r n t < 1 := by
  have hs : (G r n t)ᵀ = G r n t := by
    ext a c
    exact gramSymm _ _ c a
  obtain ⟨x,hx,hp⟩ := someH hr hn
  have hg := strictG hr hn t
  have ht := hp.trans_le (Gram.traceLower hs hg (positiveH r hn) hx)
  have hpos := pos_of_mul_pos_left ht (hg x hx).le
  have hq : 0 < (((2*k r n+R r n).choose (R r n)):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : R r n ≤ 2*k r n+R r n)
  unfold profile
  dsimp
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  exact lt_add_of_pos_left _ (by positivity)

end Formula
end
end
end Multipartite
