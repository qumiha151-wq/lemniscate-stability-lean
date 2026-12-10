import LengthGrowth.ActualFlow.RadialLengthLimit

noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

def radialCross (z v : ℂ) : ℝ := (conj z*v).im
def materialPolarPosition (R : ℝ) (r θ : ℝ → ℝ) (u : ℝ) := scalePosition R (polarPosition r) (θ u)

/-- A uniformly small radial slope forces a positive angle derivative when
measured directly from the material position and tangent. Its lower bound
does not involve a derivative of the inverse coordinate. -/
theorem material_chart_margin {R u b p : ℝ} (pr : 0<R) {r θ : ℝ → ℝ}
    (dθ : HasDerivAt θ b u) (pb : 0≤b) (dr : HasDerivAt r p (θ u))
    (small : |r (θ u)-1|+|p|≤1/2) :
    R/2 ≤ ‖materialPolarPosition R r θ u‖ ∧
      R*speed (materialPolarPosition R r θ) u≤8*radialCross (materialPolarPosition R r θ u)
        (deriv (materialPolarPosition R r θ) u) := by
  let r₀ := r (θ u)
  let a := axis (θ u)
  let v : ℂ := a*((p:ℂ)+(r₀:ℂ)*Complex.I)
  have lo : 1/2≤r₀ := by dsimp [r₀];linarith [neg_le_abs (r (θ u)-1),abs_nonneg p]
  have rpos : 0<r₀ := by linarith
  have ht := ((polarPosition_deriv dr).scomp u dθ).const_smul R
  have V : deriv (materialPolarPosition R r θ) u = (R:ℂ)*(b:ℂ)*v := by
    have deriv : HasDerivAt (materialPolarPosition R r θ) ((R:ℂ)*(b:ℂ)*v) u := by
      apply ht.congr_deriv
      change R • (b • v)=(R:ℂ)*(b:ℂ)*v
      simp [Complex.real_smul,mul_assoc]
    exact deriv.deriv
  have X : materialPolarPosition R r θ u=(R:ℂ)*(r₀:ℂ)*a := by
    simp [materialPolarPosition,scalePosition,polarPosition,r₀,a,Complex.real_smul,mul_assoc]
  have normPos : ‖materialPolarPosition R r θ u‖ = R*r₀ := by
    rw [X,norm_mul,norm_mul,axis_norm,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pr,abs_of_pos rpos,mul_one]
  have normv : ‖v‖ ≤ 2 := by
    change ‖axis (θ u)*((p:ℂ)+(r₀:ℂ)*Complex.I)‖≤2
    rw [norm_mul,axis_norm,one_mul]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos rpos]
    dsimp [r₀]
    linarith [le_abs_self (r (θ u)-1)]
  have speedBound : speed (materialPolarPosition R r θ) u≤2*R*b := by
    rw [speed,V,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos pr,abs_of_nonneg pb]
    nlinarith [mul_le_mul_of_nonneg_left normv (mul_nonneg pr.le pb)]
  have ee : conj a*a=1 := by rw [Complex.conj_mul',axis_norm];norm_num
  have det : radialCross (materialPolarPosition R r θ u) (deriv (materialPolarPosition R r θ) u) = R^2*b*r₀^2 := by
    rw [X,V,radialCross]
    have factor : conj ((R:ℂ)*(r₀:ℂ)*a)*((R:ℂ)*(b:ℂ)*v) =
        ((R^2*b*r₀:ℝ):ℂ)*((p:ℂ)+(r₀:ℂ)*Complex.I) := by
      dsimp [v];rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
      push_cast
      linear_combination (R:ℂ)^2*(b:ℂ)*(r₀:ℂ)*((p:ℂ)+(r₀:ℂ)*Complex.I)*ee
    rw [factor]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
      Complex.mul_re,Complex.I_re,Complex.I_im,Complex.add_re]
    ring
  rw [normPos,det]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left lo pr.le],?_⟩
  have sq : 1/4≤r₀^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0≤r₀+1/2 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left speedBound pr.le,
    mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg R) pb)]

/-- At a finite candidate chart endpoint, continuity of the actual position
and tangent retains positive radius and angular transversality. This is
pointwise in the material label and does not assume an endpoint chart. -/
theorem material_endpoint {T : ℝ} {R : ℝ → ℝ} {X V : ℝ → ℂ}
    (cr : ContinuousAt R T) (cx : ContinuousAt X T) (cv : ContinuousAt V T)
    (radius : 0 < R T) (immersed : V T ≠ 0)
    (before : ∀ᶠ t in 𝓝[<] T, R t/2 ≤ ‖X t‖ ∧ R t*‖V t‖ ≤ 8*radialCross (X t) (V t)) :
    0 < ‖X T‖ ∧ 0 < radialCross (X T) (V T) := by
  have rr : R T / 2 ≤ ‖X T‖ := le_of_tendsto_of_tendsto
    ((cr.div_const 2).tendsto.mono_left nhdsWithin_le_nhds)
    (cx.norm.tendsto.mono_left nhdsWithin_le_nhds) (before.mono (fun _ ht=>ht.1))
  have cc : ContinuousAt (fun t=>8*radialCross (X t) (V t)) T := by
    unfold radialCross; fun_prop
  have dd : R T*‖V T‖ ≤ 8*radialCross (X T) (V T) := le_of_tendsto_of_tendsto
    ((cr.mul cv.norm).tendsto.mono_left nhdsWithin_le_nhds)
    (cc.tendsto.mono_left nhdsWithin_le_nhds) (before.mono (fun _ ht=>ht.2))
  exact ⟨by linarith,by linarith [mul_pos radius (norm_pos_iff.mpr immersed)]⟩

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.material_chart_margin
#print axioms LengthGrowth.RadialWiener.material_endpoint
