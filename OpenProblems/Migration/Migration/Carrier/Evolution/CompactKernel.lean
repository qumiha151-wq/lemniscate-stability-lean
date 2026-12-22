import Migration.Carrier.Evolution.RateSegment

/-! # One smooth compact-parameter profile generates all time kernels, including coincident endpoints -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ}

abbrev Window := ℝ × ℝ × ℝ

def windows (A B : ℝ) : Set Window := Icc 0 1 ×ˢ Icc A B ×ˢ Icc A B

def profile (c : ℝ × ℝ → ℝ) (d : ℝ) (p : Window × ℝ) : ℂ :=
  decayProfile d (p.1.1,along c p.1.2.1 p.1.2.2 p.2)

def damping (c : ℝ × ℝ → ℝ) (s t r x : ℝ) : ℂ :=
  Real.exp (-r * along c s t x)

theorem compact_windows (A B : ℝ) : IsCompact (windows A B) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem window_mem (a : s ∈ Icc A B) (b : t ∈ Icc A B) (h : 0 ≤ r) :
    ((1+r)⁻¹,s,t) ∈ windows A B :=
  ⟨⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩,a,b⟩

theorem Rate.smooth_along (h : Rate c A B d) :
    ContDiff ℝ ∞ (fun p : Window × ℝ => along c p.1.2.1 p.1.2.2 p.2) := by
  let F := fun z : (Window × ℝ) × ℝ =>
    c ((z.1.1.2.2-z.1.1.2.1)*z.2+z.1.1.2.1,z.1.2)
  have y : ContDiff ℝ ∞ F := by
    have v : ContDiff ℝ ∞ (fun z : (Window × ℝ) × ℝ => z.1.1.2) :=
      contDiff_fst.fst.snd
    exact h.smooth.comp ((((v.snd.sub v.fst).mul contDiff_snd).add v.fst).prodMk
      contDiff_fst.snd)
  simpa only [show (fun p : Window × ℝ => along c p.1.2.1 p.1.2.2 p.2) =
    unitAvg F from funext fun _ => (unitAvg_interval F _).symm] using unitAvg_smooth y

theorem Rate.profile_smooth (h : Rate c A B d) : ContDiff ℝ ∞ (profile c d) :=
  Complex.ofRealCLM.contDiff.comp
    ((smooth_decay h.pos).comp (contDiff_fst.fst.prodMk h.smooth_along))

theorem Rate.profile_period (h : Rate c A B d) (w : Window) (x : ℝ) :
    profile c d (w,x+2*π) = profile c d (w,x) := by simp only [profile,h.along_period]

theorem Rate.factor (h : Rate c A B d) (a : s ∈ Icc A B) (b : t ∈ Icc A B)
    (j : 0 ≤ r) (x : ℝ) :
    damping c s t r x = (Real.exp (-d*r) : ℂ) * profile c d (((1+r)⁻¹,s,t),x) := by
  unfold damping profile
  rw [decay_eq h.pos (h.along_lower a b x) j,Complex.ofReal_mul]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.profile_smooth
#print axioms MigrationGeometry.Carrier.Evolution.Rate.factor
