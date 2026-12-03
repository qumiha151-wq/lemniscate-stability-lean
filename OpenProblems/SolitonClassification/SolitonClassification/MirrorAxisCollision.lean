import SolitonClassification.SixfoldSectorGluing
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
open Set Complex
open scoped ComplexConjugate
namespace ClosedSimilarity.SixfoldSector

private theorem phase_im (a : ℝ) : (phase a).im=Real.sin a := by
  simp [phase,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

private theorem phase_neg_mul (a : ℝ) : phase a*phase (-a)=1 := by
  rw [←phase_add,add_neg_cancel];simp [phase]

theorem phase_full_turn (a : ℝ) (j : ℤ) :
    phase (a+(j:ℝ)*(2*Real.pi))=phase a := by
  rw [phase_add]
  have e : phase ((j:ℝ)*(2*Real.pi))=1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨j,?_⟩
    push_cast
    ring
  rw [e,mul_one]

/-- An intermediate reflection axis forces a repeated point at different
parameters modulo the proposed period. No monotonicity of the polar angle is needed. -/
theorem mirror_axis_collision {z : ℝ → ℂ} {T δ β : ℝ} (q : ℕ) (j : ℤ)
    (hT : 0<T) (hβ : 0<β) (between : β<δ) (small : δ<Real.pi)
    (continuous : Continuous z) (refl : ∀s,z (-s)=conj (z s))
    (turn : ∀s,z (s+(j:ℝ)*(2*T))=phase (2*β)*z s)
    (start : ∃r : ℝ,0<r ∧ z 0=(r:ℂ)) (finish : ∃r : ℝ,0<r ∧ z T=(r:ℂ)*phase δ) :
    ∃s∈Ioo 0 T,(phase (-β)*z s).im=0 ∧
      (s:AddCircle ((q:ℝ)*(2*T)))≠((-s+(j:ℝ)*(2*T):ℝ):AddCircle ((q:ℝ)*(2*T))) ∧
      z s=z (-s+(j:ℝ)*(2*T)) := by
  let f s:=(phase (-β)*z s).im
  have cf : Continuous f := Complex.continuous_im.comp (continuous_const.mul continuous)
  obtain ⟨r,hr,z0⟩:=start
  obtain ⟨l,hl,zT⟩:=finish
  have lo : f 0<0 := by
    simp only [f,z0,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,phase_im,Real.sin_neg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hβ (between.trans small))) hr
  have hi : 0<f T := by
    change 0<(phase (-β)*z T).im
    rw [zT,show phase (-β)*((l:ℂ)*phase δ)=(l:ℂ)*phase (δ-β) by
      rw [sub_eq_add_neg,phase_add];ring]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,phase_im]
    exact mul_pos hl (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr between) (by linarith))
  obtain ⟨s,hs,zero⟩:=intermediate_value_Icc hT.le cf.continuousOn
    (show (0:ℝ)∈Icc (f 0) (f T) from ⟨lo.le,hi.le⟩)
  have sl : 0<s := lt_of_le_of_ne hs.1 (by rintro rfl;linarith)
  have su : s<T := lt_of_le_of_ne hs.2 (by rintro rfl;linarith)
  have realAxis : conj (phase (-β)*z s)=phase (-β)*z s := by
    apply Complex.ext
    · simp
    · change -(phase (-β)*z s).im=(phase (-β)*z s).im
      change (phase (-β)*z s).im=0 at zero
      rw [zero,neg_zero]
  rw [map_mul,phase_conj,neg_neg] at realAxis
  have fixed : phase (2*β)*conj (z s)=z s := by
    rw [show 2*β=β+β by ring,phase_add,mul_assoc,realAxis,←mul_assoc,phase_neg_mul,one_mul]
  let w:= -s+(j:ℝ)*(2*T)
  refine ⟨s,⟨sl,su⟩,zero,?_,by rw [turn,refl,fixed]⟩
  intro eq
  have e0 : ((w-s:ℝ):AddCircle ((q:ℝ)*(2*T)))=0 := by rw [AddCircle.coe_sub,eq,sub_self]
  obtain ⟨m,em⟩:=(AddCircle.coe_eq_zero_iff _).mp e0
  rw [zsmul_eq_mul] at em
  let n:=j-m*(q:ℤ)
  have E : s=(n:ℝ)*T := by
    dsimp [w] at em
    dsimp [n];push_cast
    linarith only [em,show (m:ℝ)*((q:ℝ)*(2*T))=2*((m:ℝ)*q)*T by ring,
      show (j:ℝ)*(2*T)=2*((j:ℝ)*T) by ring,
      show ((j:ℝ)-(m:ℝ)*q)*T=(j:ℝ)*T-((m:ℝ)*q)*T by ring]
  have D : (n:ℝ)=s/T := (eq_div_iff hT.ne').mpr E.symm
  have h₁ : (0:ℝ)<n := D ▸ div_pos sl hT
  have h₂ : (n:ℝ)<1 := D ▸ ((div_lt_one hT).mpr su)
  have n₁ : 0<n := by exact_mod_cast h₁
  have n₂ : n<1 := by exact_mod_cast h₂
  omega

end ClosedSimilarity.SixfoldSector
#print axioms ClosedSimilarity.SixfoldSector.mirror_axis_collision
