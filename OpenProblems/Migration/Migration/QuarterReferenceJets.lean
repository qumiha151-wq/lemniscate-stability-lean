import Migration.QuarterReferenceOrbit
import Migration.QuarterTraceJets

/-! Uniform native-time angle and jet bounds, including the two endpoints. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open PhysicalModes Quarter ExactInitial GeometricRate AngleRecovery AngularReality
set_option maxHeartbeats 1600000

private theorem covering (s : Icc (0:ℝ) width) :
    ∃ i : ℕ, i<4 ∧ ∃ t : Icc (0:ℝ) duration, s.val=(i:ℝ)*duration+t.val := by
  change ↥(Icc (0:ℝ) (4*duration)) at s
  have h : ∃ i : ℕ, i<4 ∧ (i:ℝ)*duration≤s.val ∧ s.val≤(i:ℝ)*duration+duration := by
    obtain ⟨lo,hi⟩ := s.property
    by_cases a : s.val≤duration
    · exact ⟨0,by decide,by simpa using lo,by simpa using a⟩
    by_cases b : s.val≤2*duration
    · exact ⟨1,by decide,by norm_num;linarith,by norm_num;linarith⟩
    by_cases c : s.val≤3*duration
    · exact ⟨2,by decide,by norm_num;linarith,by norm_num;linarith⟩
    exact ⟨3,by decide,by norm_num;linarith,by norm_num;linarith⟩
  obtain ⟨i,hi,l,u⟩ := h
  exact ⟨i,hi,⟨s.val-(i:ℝ)*duration,by constructor <;> linarith only [l,u]⟩,by simp⟩

theorem Tracked.real_at {z : Spectrum width} (tr : Tracked z) (u : Icc (0:ℝ) width) :
    reconstructedAngle z u = fun s => (θ z u.val s:ℂ) := by
  obtain ⟨_,realVal,_,spatial,_⟩ := Field.real_on_interval width_pos phase phase_periodic
    phase_smooth z tr.fixed
  have h := (nativePhase_regular width_pos z realVal spatial u.val).1
  rw [projIcc_of_mem width_pos.le u.property] at h
  exact h

structure JetBounds (z : Spectrum width) (t x : ℝ) : Prop where
  value : |θ z t x - realArchive t x| < 6/10^9
  first : |iteratedDeriv 1 (θ z t) x - iteratedDeriv 1 (realArchive t) x| < 0.0000123
  second : |iteratedDeriv 2 (θ z t) x - iteratedDeriv 2 (realArchive t) x| < 0.0252
  first_cap : |iteratedDeriv 1 (θ z t) x| ≤ 966
  second_cap : |iteratedDeriv 2 (θ z t) x| ≤ 185001

theorem Tracked.jets {z : Spectrum width} (tr : Tracked z)
    (u : ℝ) (hu : u ∈ Icc 0 width) (s : ℝ) : JetBounds z u s := by
  let v : Icc (0:ℝ) width := ⟨u,hu⟩
  obtain ⟨i,hi,t,stamp⟩ := covering v
  have e : u=(i:ℝ)*duration+t.val := stamp
  have q := (tr.track i hi t v stamp).trans_lt (budget_tight (i+1) (by omega))
  have r : reconstructedAngle z v = fun s => (θ z u s:ℂ) := tr.real_at v
  have a : reconstructedAngle (archivePath i) t = fun s => (realArchive u s:ℂ) := by
    rw [e]
    exact (archive_reconstruction i t).symm
  have sm : ContDiff ℝ 4 (realArchive u) := by
    rw [e]
    exact Complex.reCLM.contDiff.comp ((archiveSlab i).smooth t)
  have sr := tr.native.2.2.2.2.1.slice u hu
  obtain ⟨v₁,v₂⟩ := spectral_first_two z v (θ z u) sr r
  obtain ⟨w₁,w₂⟩ := spectral_first_two (archivePath i) t (realArchive u) sm a
  obtain ⟨d₀,d₁,d₂⟩ := trace_jet_gaps z (archivePath i) v t Kbound s
  rw [r,a,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at d₀
  rw [v₁,w₁,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at d₁
  rw [v₂,w₂,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at d₂
  have c₁ := (field_bound (Field.tangentRate (archivePath i)) t s).trans (archive_moments i).v
  have c₂ := (field_bound (Field.secondRate (archivePath i)) t s).trans (archive_moments i).w
  rw [w₁,Complex.norm_real,Real.norm_eq_abs] at c₁
  rw [w₂,Complex.norm_real,Real.norm_eq_abs] at c₂
  have b₁ : |iteratedDeriv 1 (θ z u) s - iteratedDeriv 1 (realArchive u) s| < 0.0000123 := by
    linarith only [d₁,q]
  have b₂ : |iteratedDeriv 2 (θ z u) s - iteratedDeriv 2 (realArchive u) s| < 0.0252 := by
    linarith only [d₂,q]
  refine ⟨d₀.trans_lt q,b₁,b₂,?_,?_⟩
  · linarith only [abs_sub_abs_le_abs_sub (iteratedDeriv 1 (θ z u) s)
      (iteratedDeriv 1 (realArchive u) s),b₁,c₁]
  · linarith only [abs_sub_abs_le_abs_sub (iteratedDeriv 2 (θ z u) s)
      (iteratedDeriv 2 (realArchive u) s),b₂,c₂]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Tracked.jets
