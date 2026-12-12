import Migration.FourierLaunchInitialJet
import Migration.RestartFieldCoefficient
import Migration.RestartDuhamelSlab

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial.WienerSeries
open PhysicalModes

def complexSeries (v : List Mode) (x : ℝ) : ℂ := series v x
private def plus (m : Mode) : ℂ := ((m.2.1:ℂ)-(m.2.2:ℂ)*Complex.I)/2
private def minus (m : Mode) : ℂ := ((m.2.1:ℂ)+(m.2.2:ℂ)*Complex.I)/2

private theorem expand (m : Mode) (v : List Mode) (x : ℝ) :
    complexSeries (m::v) x = plus m*Field.wave m.1 x+minus m*Field.wave (-(m.1:ℤ)) x+
      complexSeries v x := by
  have trig (k:ℤ) : Field.wave k x =
      Complex.cos ((((k:ℝ)*x:ℝ):ℂ)) + Complex.sin ((((k:ℝ)*x:ℝ):ℂ))*Complex.I :=
    Complex.exp_mul_I _
  have cons : series (m::v) x=(m.2.1:ℝ)*Real.cos (m.1*x)+(m.2.2:ℝ)*Real.sin (m.1*x)+series v x := by
    simp [series]
  simp only [complexSeries,cons,trig,plus,minus,Int.cast_neg,Int.cast_natCast,neg_mul,
    Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  push_cast
  linear_combination (norm:=ring_nf) (m.2.2:ℂ)*Complex.sin ((m.1:ℂ)*x)*(Complex.I_sq)

private theorem plus_minus (m : Mode) : ‖plus m‖+‖minus m‖≤(|m.2.1|+|m.2.2|:ℤ) := by
  have a:=norm_sub_le (m.2.1:ℂ) ((m.2.2:ℂ)*Complex.I)
  have b:=norm_add_le (m.2.1:ℂ) ((m.2.2:ℂ)*Complex.I)
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast] at a b
  simp only [plus,minus,norm_div,Complex.norm_ofNat,Int.cast_add,Int.cast_abs]
  linarith only [a,b]

theorem coeff_add (n : ℤ) {f g : ℝ→ℂ} (cf : Continuous f) (cg : Continuous g) :
    coeff (fun x=>f x+g x) n=coeff f n+coeff g n := by
  simp only [PhysicalModes.coeff_integral,mul_add]
  rw [intervalIntegral.integral_add (f:=fun s=>character n s*f s) (g:=fun s=>character n s*g s)
    (((character_cont n).mul cf).intervalIntegrable ..)
    (((character_cont n).mul cg).intervalIntegrable ..),smul_add]

private theorem scaled_wave (z : ℂ) (k n : ℤ) :
    coeff (fun x=>z*Field.wave k x) n=if n=k then z else 0 := by
  rw [coeff,fourierCoeffOn.const_mul,Field.coeff_wave]
  by_cases he:n=k
  · simp [he]
  · simp [he]

private theorem plus_cont (z : ℂ) (k : ℤ) : Continuous (fun x=>z*Field.wave k x) := by
  unfold Field.wave;fun_prop
private theorem series_cont (v : List Mode) : Continuous (complexSeries v) :=
  Complex.continuous_ofReal.comp (series_smooth v).continuous

theorem coeff_mass (v : List Mode) :
    Summable (fun n=>‖coeff (complexSeries v) n‖) ∧
      ∑' n,‖coeff (complexSeries v) n‖≤(totalAmplitude v:ℝ) := by
  induction v with
  | nil=>simp [complexSeries,series,PhysicalModes.coeff_integral,totalAmplitude]
  | cons m v ih=>
    let k : ℤ := m.1
    let p := fun n:ℤ=>if n=k then ‖plus m‖ else 0
    let q := fun n:ℤ=>if n= -k then ‖minus m‖ else 0
    have hp : HasSum p ‖plus m‖ := hasSum_ite_eq k _
    have hq : HasSum q ‖minus m‖ := hasSum_ite_eq (-k) _
    have diff (n : ℤ) : ‖coeff (complexSeries (m::v)) n‖≤p n+q n+‖coeff (complexSeries v) n‖ := by
      rw [show complexSeries (m::v)=_ from funext (expand m v),
        coeff_add n (f:=fun x=>plus m*Field.wave (m.1:ℤ) x+minus m*Field.wave (-(m.1:ℤ)) x)
          (g:=complexSeries v) ((plus_cont _ _).add (plus_cont _ _)) (series_cont v),
        coeff_add n (f:=fun x=>plus m*Field.wave (m.1:ℤ) x)
          (g:=fun x=>minus m*Field.wave (-(m.1:ℤ)) x) (plus_cont _ _) (plus_cont _ _),scaled_wave,scaled_wave]
      apply (norm_add_le ..).trans
      apply add_le_add_left
      apply (norm_add_le ..).trans_eq
      simp only [p,q,k,apply_ite norm,norm_zero]
    have h:=((hp.add hq).summable).add ih.1
    have hs:=Summable.of_nonneg_of_le (fun n=>norm_nonneg _) diff h
    refine ⟨hs,(hs.tsum_le_tsum diff h).trans ?_⟩
    rw [(hp.add hq).summable.tsum_add ih.1,(hp.add hq).tsum_eq]
    simpa only [totalAmplitude,List.map_cons,List.sum_cons,Int.cast_add] using add_le_add (plus_minus m) ih.2

end MigrationGeometry.RestartDuhamel.ExactInitial.WienerSeries
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.WienerSeries.coeff_mass
