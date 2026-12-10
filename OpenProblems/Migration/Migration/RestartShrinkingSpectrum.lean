import Migration.RestartDuhamelFromPDE
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel

variable {H a : ℝ}

/-- Actual restriction of a path to a shorter time interval. -/
def prefixTime (leH : a≤H) : C(Icc (0:ℝ) a,Icc (0:ℝ) H) :=
  ⟨fun t=>⟨t.1,t.2.1,t.2.2.trans leH⟩,continuous_subtype_val.subtype_mk _⟩

def prefixPath (leH : a≤H) (p : Path H) : Path a := p.comp (prefixTime leH)

theorem prefixPath_norm_le (leH : a≤H) (p : Path H) : ‖prefixPath leH p‖≤‖p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun t=>p.norm_coe_le_norm (prefixTime leH t))

def prefixSpectrum (leH : a≤H) (x : Spectrum H) : Spectrum a :=
  ⟨fun n=>prefixPath leH (x n),(lp.memℓp x).mono' (fun n=>prefixPath_norm_le leH (x n))⟩

@[simp] theorem prefixSpectrum_apply (leH : a≤H) (x : Spectrum H) (n : ℤ) (t:Icc (0:ℝ) a) :
    prefixSpectrum leH x n t=x n (prefixTime leH t) := rfl

def initialTrace (hH : 0≤H) (x : Spectrum H) : Data :=
  ⟨fun n=>x n ⟨0,le_rfl,hH⟩,(lp.memℓp x).mono' (fun n=>(x n).norm_coe_le_norm _)⟩

private def timeProduct (a:Icc (0:ℝ) H) (u:Icc (0:ℝ) 1) : Icc (0:ℝ) H :=
  ⟨a.1*u.1,mul_nonneg a.2.1 u.2.1,(mul_le_of_le_one_right a.2.1 u.2.2).trans a.2.2⟩

private def fixedMode (p:Path H) : C(Icc (0:ℝ) H,Path 1) :=
  (⟨fun z=>p (timeProduct z.1 z.2),p.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩ :
      C(Icc (0:ℝ) H × Icc (0:ℝ) 1,ℂ)).curry

private theorem fixedMode_norm (p:Path H) (a:Icc (0:ℝ) H) :
    ‖fixedMode p a‖=‖prefixPath a.2.2 p‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro u
    let t : Icc (0:ℝ) a.1 :=
      ⟨a.1*u.1,mul_nonneg a.2.1 u.2.1,mul_le_of_le_one_right a.2.1 u.2.2⟩
    exact (prefixPath a.2.2 p).norm_coe_le_norm t
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    have cover : ∃u:Icc (0:ℝ) 1,a.1*u.1=t.1 := by
      rcases eq_or_lt_of_le a.2.1 with z|h
      · refine ⟨⟨0,by constructor <;> norm_num⟩,?_⟩
        change a.1*0=t.1
        linarith only [z,t.2.1,t.2.2]
      · refine ⟨⟨t.1/a.1,div_nonneg t.2.1 h.le,(div_le_one h).mpr t.2.2⟩,?_⟩
        change a.1*(t.1/a.1)=t.1
        field_simp
    obtain ⟨u,hu⟩:=cover
    have e : timeProduct a u=prefixTime a.2.2 t := Subtype.ext hu
    have b:=(fixedMode p a).norm_coe_le_norm u
    change ‖p (timeProduct a u)‖≤_ at b
    rwa [e] at b

/-- The ℓ¹ of the component sup norms is continuous in the right time endpoint. -/
theorem continuous_prefix_norm (x:Spectrum H) :
    Continuous (fun a:Icc (0:ℝ) H=>‖prefixSpectrum a.2.2 x‖) := by
  have c:=continuous_tsum (fun n:ℤ=>(fixedMode (x n)).continuous.norm) (abs_summable x)
    (fun n a=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),fixedMode_norm]
      exact prefixPath_norm_le a.2.2 (x n))
  apply c.congr
  intro a
  rw [←abs_total (prefixSpectrum a.2.2 x)]
  exact tsum_congr (fun n=>fixedMode_norm (x n) a)

theorem prefix_zero_norm (hH:0≤H) (x:Spectrum H) :
    ‖prefixSpectrum hH x‖=‖initialTrace hH x‖ := by
  rw [←abs_total]
  have data : ‖initialTrace hH x‖=∑'n,‖initialTrace hH x n‖ := by
    simpa using lp.norm_eq_tsum_rpow (by norm_num : 0<(1:ENNReal).toReal) (initialTrace hH x)
  rw [data]
  apply tsum_congr
  intro n
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    have e : prefixTime hH t=⟨0,le_rfl,hH⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    change ‖x n (prefixTime hH t)‖≤‖x n ⟨0,le_rfl,hH⟩‖
    rw [e]
  · exact (prefixSpectrum hH x n).norm_coe_le_norm ⟨0,le_rfl,le_rfl⟩

/-- Right limit at zero. The clamp only gives the norm a real-valued domain;
inside the original time interval it is the actual varying-interval spectrum. -/
theorem tendsto_prefix_norm (hH:0≤H) (x:Spectrum H) :
    Tendsto (fun r:ℝ=>‖prefixSpectrum (projIcc 0 H hH r).2.2 x‖)
      (𝓝[>] 0) (𝓝 ‖initialTrace hH x‖) := by
  have c:=(continuous_prefix_norm x).comp (continuous_projIcc (a:=0) (b:=H) (h:=hH))
  have e : projIcc 0 H hH 0=⟨0,le_rfl,hH⟩ := by apply Subtype.ext;simp
  have z:=c.continuousAt (x:=0)
  change Tendsto (fun r:ℝ=>‖prefixSpectrum (projIcc 0 H hH r).2.2 x‖)
    (𝓝 0) (𝓝 ‖prefixSpectrum (projIcc 0 H hH 0).2.2 x‖) at z
  rw [e,prefix_zero_norm] at z
  exact z.mono_left nhdsWithin_le_nhds

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.tendsto_prefix_norm
