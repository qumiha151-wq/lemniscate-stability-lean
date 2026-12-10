import Migration.RestartAngularReality

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngularReality
variable {h : ℝ}

def reflectData (d : Data) : Data := by
  let f : ℤ→ℂ := fun n=>conj (d (-n))
  have nf (n:ℤ) : ‖f n‖=‖d (-n)‖ := Complex.norm_conj _
  let e : ℤ ≃ ℤ := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  have hs : Summable (fun n:ℤ=>‖d n‖) := by
    simpa using (lp.memℓp d).summable (by norm_num : 0<(1:ENNReal).toReal)
  have hs' : Summable ((fun n:ℤ=>‖d n‖) ∘ e) := e.summable_iff.mpr hs
  refine ⟨f,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one,nf]
  exact hs'

theorem reflect_heat (d : Data) : reflect (heat h d)=heat h (reflectData d) := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t
  change conj ((Real.exp (-(t:ℝ)*((-n:ℤ):ℝ)^4):ℂ)*d (-n))=
    (Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ)*conj (d (-n))
  simp only [map_mul,Complex.conj_ofReal,Int.cast_neg,Even.neg_pow (by decide : Even 4)]

private theorem conjugate_mode (n : ℝ) (hh : 0≤h) (f : Path h) :
    star (pathMode hh (-n) f)=pathMode hh n (star f) := by
  apply ContinuousMap.ext;intro t
  change conj (∫s in (0:ℝ)..(t:ℝ),(Real.exp ((s-(t:ℝ))*(-n)^4):ℂ)*IccExtend hh f s)=
    ∫s in (0:ℝ)..(t:ℝ),(Real.exp ((s-(t:ℝ))*n^4):ℂ)*IccExtend hh (star f) s
  rw [←intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr;intro s _
  simp only [map_mul,Complex.conj_ofReal,Even.neg_pow (by decide : Even 4)]
  rfl

theorem reflect_lift (hh : 0<h) (f : Spectrum h) :
    reflect (lift hh f)=lift hh (reflect f) := by
  apply Subtype.ext;funext n
  change star ((1+((-n:ℤ):ℝ)^2) • pathMode hh.le ((-n:ℤ):ℝ) (f (-n)))=
    (1+(n:ℝ)^2) • pathMode hh.le (n:ℝ) (star (f (-n)))
  rw [Int.cast_neg,neg_sq,star_smul,conjugate_mode]
  rfl

theorem reflect_picard (hh : 0<h) (d : Data) (x : Spectrum h) :
    reflect (picard hh d x)=picard hh (reflectData d) (reflect x) := by
  rw [picard,reflect_add,reflect_heat,reflect_lift,reflect_rhs]
  rfl

/-- Every conjugate-symmetric launch has a unique local solution in the
contraction ball, and its Fourier coefficients are conjugate symmetric at
every time of the closed launch interval, including both endpoints. -/
theorem short_time_conjugate (d : Data) (realData : ∀n,conj (d (-n))=d n) :
    ∃ h : ℝ, ∃ hh : 0<h, ∃ x : Spectrum h,
      (‖x‖≤‖d‖+1 ∧ picard hh d x=x) ∧
      (∀y : Spectrum h, ‖y‖≤‖d‖+1 ∧ picard hh d y=y → y=x) ∧
      (∀(n:ℤ)(t:Icc (0:ℝ) h),conj (x (-n) t)=x n t) := by
  obtain ⟨h,hh,x,hx,unique⟩:=short_time d
  have hd : reflectData d=d := Subtype.ext (funext realData)
  have fixed : picard hh d (reflect x)=reflect x := by
    rw [←hd,←reflect_picard,hx.2]
  have rflx : reflect x=x:=unique _ ⟨(reflect_norm x).le.trans hx.1,fixed⟩
  exact ⟨h,hh,x,hx,unique,fun n t=>congrArg (fun z : Spectrum h=>z n t) rflx⟩

end MigrationGeometry.RestartDuhamel.AngularReality
#print axioms MigrationGeometry.RestartDuhamel.AngularReality.short_time_conjugate
