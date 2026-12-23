import Migration.Carrier.MovingDensity.CommonMass

/-! # Mass and current comparison without a lower bound on either thickness -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}

theorem sin_norm (x : ℝ) : ‖si x‖ ≤ 1 := by
  simpa only [si,Complex.norm_real,Real.norm_eq_abs] using abs_sin_le_one x

theorem cos_norm (x : ℝ) : ‖co x‖ ≤ 1 := by
  simpa only [co,Complex.norm_real,Real.norm_eq_abs] using abs_cos_le_one x

theorem wave_norm (x : ℝ) : ‖wave x‖ ≤ 1 := by
  apply (norm_sub_le _ _).trans
  simp only [si,co,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (cos_sq_add_sin_sq x).le

theorem bounds (u : Phase) (m : 1≤μ) (x : ℝ) :
    μ*‖u.y x‖ + ‖u.z x‖ + u.d*‖u.a‖ ≤ u.size μ x := by
  have l := zero_lt_one.trans_le m
  have a := u.radius_pos x
  have b := Transport.rad_pos l u.pos.le x
  unfold Phase.size
  rw [add_mul (1/μ)]
  linarith [show 0≤‖deriv u.z x‖/(μ+1/u.radius x) by positivity,
    show 0≤u.radius x*‖u.b x‖ by positivity,show 0≤‖u.I x‖/Transport.rad μ u.d x by positivity,
    show 0≤1/μ*‖u.a‖ by positivity,
    show 0≤u.radius x^2*‖u.r x‖/Transport.rad μ u.d x by positivity]

theorem trace_bound (u : Phase) (m : 1≤μ) : ‖traceTerm u‖≤u.size μ 0 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.pos]
  exact (add_le_add_left (le_add_of_nonneg_left
    (mul_nonneg (zero_le_one.trans m) (norm_nonneg _))) _).trans (bounds u m 0)

theorem rests (u : Phase) (m : 1≤μ) (x : ℝ) :
    ‖densityRest u x‖ ≤ u.size μ x + u.size μ 0 ∧
    ‖streamRest u x‖ ≤ u.size μ x + u.size μ 0 := by
  have c {A B : ℂ} (h : ‖A‖ ≤ 1) : ‖A * B‖ ≤ ‖B‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have w : ‖u.z x‖ + ‖u.y x‖ ≤ u.size μ x := by
    linarith [bounds u m x,le_mul_of_one_le_left (norm_nonneg (u.y x)) m,
      mul_nonneg u.pos.le (norm_nonneg (u.a))]
  have y : ‖u.y x‖ ≤ u.size μ x := (le_add_of_nonneg_left (norm_nonneg _)).trans w
  have v : ‖si x * co x‖≤1 := (c (sin_norm x)).trans (cos_norm x)
  constructor
  · apply (norm_add_le _ _).trans
    exact add_le_add ((norm_sub_le _ _).trans
      ((add_le_add (c (cos_norm x)) (c (sin_norm x))).trans w))
      ((c (wave_norm x)).trans (trace_bound u m))
  · exact (norm_add_le _ _).trans
      (add_le_add ((c (cos_norm x)).trans y) ((c v).trans (trace_bound u m)))

end

/-! ## Uniform mass comparison between two arbitrary thin positive charts -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}

def cost (d N : ℝ) := (213820*Phase.heightC)*Peaks.cost d*N

theorem difference (m : 1≤μ) (a : ∀ q, u.size μ q≤K)
    (b : ∀ q, v.size μ q≤L) (f : core v=core u) (g : stream v=stream u) (x : ℝ) :
    ‖density v x - density u x‖ ≤ 2*(v.d*L+u.d*K) ∧
    ‖v.I x/v.om - u.I x/u.om‖ ≤ 2*(v.d*L+u.d*K) := by
  have p {y z : ℂ} (i : ‖y‖≤v.size μ x+v.size μ 0)
      (j : ‖z‖≤u.size μ x+u.size μ 0) :
      ‖(v.d:ℂ)*y - (u.d:ℂ)*z‖ ≤ 2*(v.d*L+u.d*K) := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos v.pos,abs_of_pos u.pos]
    linarith [mul_le_mul_of_nonneg_left (i.trans (add_le_add (b x) (b 0))) v.pos.le,
      mul_le_mul_of_nonneg_left (j.trans (add_le_add (a x) (a 0))) u.pos.le]
  rw [density_split,density_split,stream_split,stream_split,f,g,add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub]
  exact ⟨p (rests v m x).1 (rests u m x).1,p (rests v m x).2 (rests u m x).2⟩

theorem compare (a : u.Data μ K) (b : v.Data μ L) (j : Continuous u.r)
    (k : Continuous v.r) (d : u.d≤1/200000000) (l : v.d≤1/200000000)
    (e : v.om=u.om) (f : forcing v=forcing u) (g : v.P=u.P) (x : ℝ) :
    ‖density v x-density u x‖ ≤ 2*(v.d*cost v.d L + u.d*cost u.d K) ∧
    ‖v.I x/v.om - u.I x/u.om‖ ≤ 2*(v.d*cost v.d L + u.d*cost u.d K) := by
  have r : u.Periodic := ⟨a.py,a.pz,a.pb,a.pi,j⟩
  have s : v.Periodic := ⟨b.py,b.pz,b.pb,b.pi,k⟩
  obtain ⟨i,t,_⟩ := common r s a.hz e f g
  exact difference a.one (a.resolvent j d) (b.resolvent k l) i t x

end

/-! ## A bound in terms of the larger thickness only, with no lower cutoff -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {B : ℝ}

theorem cost_monotone (p : 0<d) (r : d≤B) (s : B≤1/2) :
    d * Peaks.cost d ≤ B * Peaks.cost B := by
  have b := p.trans_le r
  have z := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos b p)) p.le
  rw [mul_sub,mul_div_cancel₀ _ p.ne',mul_one] at z
  have a : Peaks.cost d = Peaks.cost B + Real.log (B/d) := by
    unfold Peaks.cost
    rw [log_div (by norm_num) p.ne',log_div (by norm_num) b.ne',log_div b.ne' p.ne']
    ring
  rw [a]
  nlinarith [Peaks.cost_ge b s]

theorem cost_max (p : 0<d) (r : d≤B) (s : B≤1/2) (l : 0≤K) :
    d * cost d K ≤ B * cost B K := by
  have c : 0<Phase.heightC := by linarith [Phase.height_large]
  have y := mul_le_mul_of_nonneg_right (cost_monotone p r s)
    (show 0≤213820*Phase.heightC*K by positivity)
  unfold cost
  linarith

theorem uniform (a : u.Data μ K) (b : v.Data μ K) (j : Continuous u.r)
    (k : Continuous v.r) (d : u.d≤B) (l : v.d≤B) (s : B≤1/200000000)
    (e : v.om=u.om) (f : forcing v=forcing u) (g : v.P=u.P) (x : ℝ) :
    ‖density v x-density u x‖ ≤ 4*B*cost B K ∧
    ‖v.I x-u.I x‖ ≤ μ^2*(4*B*cost B K) := by
  obtain ⟨m,t⟩ := compare a b j k (d.trans s) (l.trans s) e f g x
  have p : B≤1/2 := by linarith
  have r : 2*(v.d*cost v.d K + u.d*cost u.d K) ≤ 4*B*cost B K := by
    linarith [cost_max u.pos d p a.pn,cost_max v.pos l p a.pn]
  refine ⟨m.trans r,?_⟩
  rw [e,←sub_div] at t
  have q := mul_le_mul (Root.norm a.hz a.m) (t.trans r) (norm_nonneg _) (sq_nonneg _)
  rwa [←norm_mul,mul_div_cancel₀ _ u.freq] at q

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.rests
#print axioms MigrationGeometry.Carrier.MovingDensity.compare
#print axioms MigrationGeometry.Carrier.MovingDensity.difference
#print axioms MigrationGeometry.Carrier.MovingDensity.uniform
#print axioms MigrationGeometry.Carrier.MovingDensity.cost_monotone
