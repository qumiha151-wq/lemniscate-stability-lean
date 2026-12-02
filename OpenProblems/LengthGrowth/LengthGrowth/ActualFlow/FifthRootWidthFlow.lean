import LengthGrowth.ActualFlow.StripFifthPower
import LengthGrowth.ActualFlow.ForwardRescaling
import LengthGrowth.ActualFlow.ForceTailBudget

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

theorem strip_width_fifth_dissipation {r t:ℝ} (ht:0≤t) (hr:0<r) (strip:c.FitsPhysicalStrip r t) :
    (1:ℝ)/2^160 ≤ r^5*c.dissipation t := by
  let cr:=c.rescaled r⁻¹ t (inv_pos.mpr hr) ht
  let p:=cr.regularPositionAt (t:=0) (by norm_num)
  obtain ⟨z,h,zu,fit⟩:=strip
  have sc (u:ℝ) : p.closedFrenetCurve.curve u = r⁻¹ • c.position t (p.arclengthInverse u) := by
    change cr.position 0 (p.arclengthInverse u)=_
    simp only [cr,rescaled_position,zero_div,add_zero]
  have fit' (u:ℝ) : |(z*p.closedFrenetCurve.curve u).im-r⁻¹*h|≤1 := by
    rw [sc,Complex.real_smul,show z*(((r⁻¹:ℝ):ℂ)*c.position t (p.arclengthInverse u)) =
      ((r⁻¹:ℝ):ℂ)*(z*c.position t (p.arclengthInverse u)) by ring]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,←mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hr)]
    simpa only [inv_mul_cancel₀ hr.ne',Complex.mul_im] using
      mul_le_mul_of_nonneg_left (fit (p.arclengthInverse u)) (inv_pos.mpr hr).le
  have bound:=p.closedFrenetCurve.unit_strip_fifth_force zu fit'
  rw [p.closedFrenetCurve_dissipation] at bound
  change (1:ℝ)/2^160≤cr.dissipation 0 at bound
  simpa only [cr,rescaled_dissipation,zero_div,add_zero,inv_pow,div_inv_eq_mul,mul_comm,mul_zero,zero_mul] using bound

theorem exists_wide_slice_fifth_root (flow : c.IsNormalFEF) {s t:ℝ} (hs:0≤s) (st:s<t) :
    ∃u∈Icc s t, ∀r:ℝ,0<r → c.FitsPhysicalStrip r u →
      (t-s)/2^160 ≤ r^5*(c.energy s-c.energy t) := by
  have sub : Icc s t ⊆ Ici 0 := fun _ hx=>hs.trans hx.1
  have cont:=c.dissipation_continuousOn.mono sub
  obtain ⟨u,hu,mn⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr st.le) cont
  have ave:=intervalIntegral.integral_mono_on (μ:=volume) st.le (intervalIntegrable_const (c:=c.dissipation u))
    (cont.intervalIntegrable_of_Icc st.le) (fun v hv=>mn hv)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ave
  have eq:=c.energy_add_integral_dissipation flow hs st.le
  refine ⟨u,hu,?_⟩
  intro r hr fit
  have bound:=c.strip_width_fifth_dissipation (sub hu) hr fit
  have b:=mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr st.le)
  have d:=mul_le_mul_of_nonneg_left (show (t-s)*c.dissipation u≤c.energy s-c.energy t by linarith only [ave,eq])
    (pow_nonneg hr.le 5)
  linarith only [b,d]

/-- For each amplitude, times of containment in some strip of half-width
A t^(1/5) have finite logarithmic measure. Direction and center are free. -/
theorem thin_fifth_root_times_log_integrable (flow : c.IsNormalFEF) {A s:ℝ} (ap:0<A) (sp:0<s) :
    IntegrableOn (fun t:ℝ=>1/t) {t:ℝ | s<t ∧ c.FitsPhysicalStrip (A*t^(1/5:ℝ)) t} := by
  let S: Set ℝ := {t:ℝ | s<t ∧ c.FitsPhysicalStrip (A*t^(1/5:ℝ)) t}
  let C:ℝ := 2^160*A^5
  let H: Set ℝ := {t∈Ici s | 1≤C*c.dissipation t*t}
  have cont := c.dissipation_continuousOn.mono (show Ici s⊆Ici 0 from Ici_subset_Ici.mpr sp.le)
  have hm : MeasurableSet H :=
    (isClosed_Ici.isClosed_le continuousOn_const ((cont.const_mul C).mul continuousOn_id)).measurableSet
  have sub : S ⊆ H := by
    intro t ht
    have tp:=sp.trans ht.1
    have low:=c.strip_width_fifth_dissipation tp.le (mul_pos ap (Real.rpow_pos_of_pos tp _)) ht.2
    have pow : (A*t^(1/5:ℝ))^5=A^5*t := by
      rw [mul_pow,←Real.rpow_natCast (t^(1/5:ℝ)) 5,←Real.rpow_mul tp.le]
      norm_num
    rw [pow] at low
    refine ⟨ht.1.le,?_⟩
    dsimp [C]
    linarith only [low]
  have hi : IntegrableOn (fun t=>C*c.dissipation t) (Ioi (s/2)) :=
    (c.force_dissipation_tail_integrable flow (half_pos sp)).const_mul C
  have major := hi.mono_set (show H⊆Ioi (s/2) from fun t ht=>lt_of_lt_of_le (half_lt_self sp) ht.1)
  have h : IntegrableOn (fun t:ℝ=>1/t) H := by
    apply major.mono' (by fun_prop)
    apply ae_restrict_of_forall_mem hm
    intro t ht
    have tp:=sp.trans_le ht.1
    rw [Real.norm_of_nonneg (one_div_pos.mpr tp).le]
    exact (div_le_iff₀ tp).mpr ht.2
  exact h.mono_set sub

theorem dyadic_width_exceeds_fifth_root (flow : c.IsNormalFEF) {A:ℝ} (ap:0<A) :
    ∀ᶠ s in atTop, ∃u∈Icc s (2*s), ¬c.FitsPhysicalStrip (A*u^(1/5:ℝ)) u := by
  let K:ℝ := 2*(2^160)*A^5
  have kp : 0<K := by dsimp [K];positivity
  let S := c.energy '' Ici 1
  have ne : S.Nonempty := ⟨c.energy 1,1,mem_Ici.mpr le_rfl,rfl⟩
  have low : BddBelow S := ⟨0,by rintro _ ⟨x,_,rfl⟩;exact c.energy_nonneg x⟩
  obtain ⟨_,⟨v,hv,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne
    (show sInf S<sInf S+1/K from lt_add_of_pos_right _ (one_div_pos.mpr kp))
  change 1≤v at hv
  filter_upwards [eventually_ge_atTop v] with s sv
  have sp : 0<s := by linarith
  obtain ⟨u,hu,wide⟩:=c.exists_wide_slice_fifth_root flow sp.le (show s<2*s by linarith)
  refine ⟨u,hu,?_⟩
  intro fit
  have up:=sp.trans_le hu.1
  have eq : (A*u^(1/5:ℝ))^5=A^5*u := by
    rw [mul_pow,←Real.rpow_natCast (u^(1/5:ℝ)) 5,←Real.rpow_mul up.le]
    norm_num
  have bad:=wide _ (mul_pos ap (Real.rpow_pos_of_pos up _)) fit
  rw [eq] at bad
  have e:=c.energy_le_of_le flow (show 0≤v by linarith) sv
  have infimum:=csInf_le low (show c.energy (2*s)∈S from ⟨2*s,by change 1≤2*s;linarith,rfl⟩)
  have loss : c.energy s-c.energy (2*s)<1/K := by linarith only [near,e,infimum]
  have less:=(lt_div_iff₀ kp).mp loss
  have nonneg:=sub_nonneg.mpr (c.energy_le_of_le flow sp.le (by linarith : s≤2*s))
  have small:=mul_lt_mul_of_pos_right less sp
  have cap:=mul_le_mul_of_nonneg_right hu.2 (mul_nonneg (pow_nonneg ap.le 5) nonneg)
  dsimp only [K] at small
  nlinarith only [bad,small,cap]

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.strip_width_fifth_dissipation
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.thin_fifth_root_times_log_integrable
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.dyadic_width_exceeds_fifth_root
