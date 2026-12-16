import Migration.Focus.Compactness
import Migration.Focus.Parity
import Migration.Focus.ThinTest

/-! The unique small nonzero mode, the optimal constant and the flat limit. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
namespace Oval

/-- A real, nonzero, periodic eigenfunction of h ↦ h''+Qh. -/
def Mode (E : Oval) (k : ℝ) (h : ℝ → ℝ) : Prop :=
  0<mass h ∧ ∃ y, E.Solution h y (fun x => k*h x)

variable {E : Oval} {h u y : ℝ → ℝ} {k : ℝ}
namespace Solution
variable (s : E.Solution h y (fun x => k*h x))
include s

theorem orth_kernel (z : k≠0) : E.Compatible h := by
  have a := s.compatible
  change prod E.A (fun x => k*h x)=0 ∧ prod E.B (fun x => k*h x)=0 at a
  rw [prod_scale_right,prod_scale_right] at a
  exact ⟨(mul_eq_zero.mp a.1).resolve_left z,(mul_eq_zero.mp a.2).resolve_left z⟩

theorem compression (z : k≠0) (c : Continuous u) (m : E.Compatible u) :
    prod u (E.frame.H h)=k⁻¹*prod u h := by
  have w := s.proj_eq
  rw [E.frame_inv s.cf,E.frame.scale] at w
  have v := congrArg (prod u) w
  rw [prod_scale_right,prod_comm u (fun t => h t-E.proj h y t),
    prod_sub s.ch (E.proj_cont h y) c,m.proj c h y,sub_zero,prod_comm h u] at v
  rw [←v,inv_mul_cancel_left₀ z]

theorem rayleigh (z : k≠0) :
    prod h (E.frame.H h)=k⁻¹*mass h := by
  rw [s.compression z s.ch (s.orth_kernel z),prod_self]

theorem reciprocals (z : k≠0) (m : 0<mass h) :
    -(1/2) ≤ k⁻¹ ∧ k⁻¹ ≤ E.frame.top := by
  have i := (E.frame.global_quad s.ch s.ph).1
  rw [s.rayleigh z] at i
  exact ⟨le_of_mul_le_mul_right (by linarith : -(1/2)*mass h ≤ k⁻¹*mass h) m,
    E.frame.le_top s.ch s.ph m (s.rayleigh z).ge⟩

theorem actual_gap (z : k≠0) (m : 0<mass h) :
    k ≤ -2 ∨ (E.a+E.b)/E.R ≤ k := by
  have r := s.reciprocals z m
  rcases z.lt_or_gt with j|j
  · left
    have i := mul_le_mul_of_nonpos_right r.1 j.le
    rw [inv_mul_cancel₀ z] at i;linarith
  right
  have i := r.2.trans E.frame.top_le
  rw [E.frame_μ,← R] at i
  rw [div_le_iff₀ E.Rpos]
  rw [inv_eq_one_div,div_le_div_iff₀ j (add_pos E.ha E.hb)] at i
  linarith

theorem edge (z : k≠0) (m : 0<mass h) (j : |k|<2) : 1/2<k⁻¹ := by
  have r := s.actual_gap z m
  have b := abs_lt.mp j
  have v : 0<k := (div_pos (add_pos E.ha E.hb) E.Rpos).trans_le
    (r.resolve_left (by linarith [b.1]))
  rw [inv_eq_one_div,lt_div_iff₀ v];linarith [b.2]

end Solution

variable (E)
theorem major (ab : E.b≤E.a) : 1/2 ≤ mass E.frame.X := by
  change 1/2 ≤ mass E.X₀
  rw [E.masses.1,le_div_iff₀ (add_pos E.ha E.hb)]
  linarith

theorem edge_exists (ab : E.b≤E.a) (t : 1/2<E.frame.top) :
    ∃ u, E.Mode E.frame.top⁻¹ u ∧ Function.Antiperiodic u π ∧
      prod E.X₀ u=E.frame.top ∧ E.frame.H u=fun x => E.frame.top*u x := by
  obtain ⟨u,c,p,z,m,j⟩ := E.frame.top_eigen t (E.major ab)
  refine ⟨u,⟨m,?_⟩,p,z,j⟩
  have a : Continuous (fun x => E.frame.top⁻¹*u x) := continuous_const.mul c
  have q : Function.Antiperiodic (fun x => E.frame.top⁻¹*u x) π := fun x => by simp [p x]
  obtain ⟨y,s⟩ := E.inverse a (anti_period q) (E.anti_compatible q)
  have e : E.inv (fun x => E.frame.top⁻¹*u x)=u := by
    rw [E.frame_inv a,E.frame.scale,j]
    funext x;rw [inv_mul_cancel_left₀ (by linarith : E.frame.top≠0)]
  rw [e] at s
  exact ⟨y,s⟩
end Oval

end

section

open Real
namespace Oval
variable (E : Oval)

/-- All modes with 0<|k|<2 are accounted for, without assuming thinness. -/
theorem small_mode_iff (ab : E.b ≤ E.a) :
    (∃ k h, k ≠ 0 ∧ |k| < 2 ∧ E.Mode k h) ↔ 1/2 < E.frame.top := by
  constructor
  · rintro ⟨k,h,z,j,m,y,s⟩
    exact (s.edge z m j).trans_le (s.reciprocals z m).2
  intro t
  have p : 0<E.frame.top := by linarith
  obtain ⟨u,m,_⟩ := E.edge_exists ab t
  refine ⟨_,u,(inv_pos.mpr p).ne',?_,m⟩
  rw [abs_of_pos (inv_pos.mpr p),inv_eq_one_div,div_lt_iff₀ p]
  linarith

theorem simple_edge (ab : E.b ≤ E.a) (t : 1/2 < E.frame.top) :
    ∃ u, E.Mode E.frame.top⁻¹ u ∧ Function.Antiperiodic u π ∧
      prod E.X₀ u=E.frame.top ∧
      ∀ (k : ℝ) (h : ℝ → ℝ), E.Mode k h → k≠0 → |k| < 2 →
        k=E.frame.top⁻¹ ∧ ∃ d : ℝ, h=fun x => d*u x := by
  obtain ⟨u,m,p,i,e⟩ := E.edge_exists ab t
  refine ⟨u,m,p,i,?_⟩
  obtain ⟨v,r⟩ := m.2
  rintro k h ⟨n,y,s⟩ z j
  have a := E.frame.rigidity t (E.major ab) r.ch r.ph i e s.ch s.ph n (s.edge z n j)
    (s.rayleigh z) (s.compression z r.ch (E.anti_compatible p))
  exact ⟨by rw [←a.1,inv_inv],a.2⟩

/-- The optimal uniform squared constant even if the solution can be chosen
separately for every compatible right hand side. -/
def Allows (B : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f T → E.Compatible f →
    ∃ h y : ℝ → ℝ, E.Solution h y f ∧ mass h ≤ B*mass f

theorem optimal (ab : E.b ≤ E.a) (t : 1/2 < E.frame.top) (B : ℝ) :
    E.Allows B ↔ E.frame.top^2 ≤ B := by
  constructor
  · intro k
    obtain ⟨u,m,p,i,e⟩ := E.edge_exists ab t
    obtain ⟨v,r⟩ := m.2
    obtain ⟨h,y,s,l⟩ := k u r.ch r.ph (E.anti_compatible p)
    have g := (s.anti_minimum p).trans l
    rw [E.frame_inv r.ch,e,mass_scale] at g
    exact le_of_mul_le_mul_right g m.1
  intro k f a p m
  obtain ⟨y,s⟩ := E.inverse a p m
  refine ⟨E.inv f,y,s,?_⟩
  rw [E.frame_inv a]
  exact (E.frame.top_norm t a p).trans (mul_le_mul_of_nonneg_right k (mass_nn f))

theorem orthogonal_gap (t : 1/2 < E.frame.top) {h y f : ℝ → ℝ}
    (s : E.Solution h y f) (m : E.Compatible h) :
    mass h ≤ E.frame.top^2*mass f := by
  refine (s.minimum m).trans ?_
  rw [E.frame_inv s.cf]
  exact E.frame.top_norm t s.cf s.pf

end Oval

end

section

open Real
namespace Oval
variable (E : Oval)

def η := E.b/E.a
def first := E.frame.top⁻¹
theorem η_pos : 0 < E.η := div_pos E.hb E.ha
theorem long_side (h : E.η ≤ 1/10) : E.b ≤ E.a := by
  rw [η,div_le_iff₀ E.ha] at h
  linarith [E.ha]

theorem thin_top (h : E.η ≤ 1/10) :
    1-E.η-26*E.η^2 ≤ E.frame.top ∧ E.frame.top ≤ 1/(1+E.η) := by
  have z : E.b ≤ E.a/4 := by
    rw [η,div_le_iff₀ E.ha] at h
    linarith [E.ha]
  have m : 0<mass E.X₀ := by rw [E.masses.1];exact div_pos E.ha (add_pos E.ha E.hb)
  constructor
  · apply E.frame.le_top E.contX E.perX m
    rw [←E.frame_inv E.contX]
    exact E.thin_trial z
  apply E.frame.top_le.trans
  rw [E.frame_μ,max_eq_left (E.long_side h),η]
  have a := E.ha
  have b := E.hb
  field_simp
  exact le_rfl

theorem thin_pos (h : E.η ≤ 1/10) : 16/25 ≤ E.frame.top := by
  have j := pow_le_pow_left₀ E.η_pos.le h 2
  linarith [(E.thin_top h).1]
theorem thin_edge (h : E.η ≤ 1/10) : 1/2 < E.frame.top := by linarith [E.thin_pos h]

theorem thin_asymptotic (h : E.η ≤ 1/10) :
    1+E.η ≤ E.first ∧ E.first ≤ 1+E.η+47*E.η^2 ∧ E.first<2 := by
  have e := E.η_pos
  have i := E.thin_pos h
  have p : 0<E.frame.top := by linarith
  have j := (E.thin_top h).1
  have m := (div_le_iff₀ p).2 (show (1:ℝ) ≤ (1+E.η+47*E.η^2)*E.frame.top by
    have z := mul_le_mul_of_nonneg_left j (show 0 ≤ 1+E.η by positivity)
    have y := mul_le_mul_of_nonneg_right (show 27+26*E.η ≤ 47*E.frame.top by linarith)
      (sq_nonneg E.η)
    linarith)
  have k := (le_div_iff₀ (show 0<1+E.η by positivity)).mp (E.thin_top h).2
  rw [first,inv_eq_one_div]
  exact ⟨(le_div_iff₀ p).mpr (by linarith),m,(div_lt_iff₀ p).mpr (by linarith)⟩

theorem thin_spectrum (h : E.η ≤ 1/10) :
    1+E.η ≤ E.first ∧ E.first ≤ 1+E.η+47*E.η^2 ∧ E.first<2 ∧
    ∃ u, E.Mode E.first u ∧ Function.Antiperiodic u π ∧
      prod E.X₀ u=E.frame.top ∧
      ∀ (k : ℝ) (g : ℝ → ℝ), E.Mode k g → k≠0 → |k| < 2 →
        k=E.first ∧ ∃ d : ℝ, g=fun x => d*u x := by
  have j := E.thin_asymptotic h
  exact ⟨j.1,j.2.1,j.2.2,E.simple_edge (E.long_side h) (E.thin_edge h)⟩

theorem thin_optimal (h : E.η ≤ 1/10) (B : ℝ) : E.Allows B ↔ E.frame.top^2 ≤ B :=
  E.optimal (E.long_side h) (E.thin_edge h) B

/-- Any degenerating family, without restrictions on absolute scale or
on the way the aspect ratio tends to zero. -/
theorem thin_limit {α : Type*} {l : Filter α} {G : α → Oval}
    (h : Tendsto (fun i => (G i).η) l (𝓝 0)) :
    Tendsto (fun i => ((G i).first-1)/(G i).η) l (𝓝 1) := by
  have p := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))
  have a := (h.const_mul 47).const_add 1
  rw [mul_zero,add_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds a ?_ ?_
  · filter_upwards [p] with i b
    exact (le_div_iff₀ (G i).η_pos).mpr (by linarith [((G i).thin_asymptotic b.le).1])
  filter_upwards [p] with i b
  exact (div_le_iff₀ (G i).η_pos).mpr (by linarith [((G i).thin_asymptotic b.le).2.1])
end Oval

end

end MigrationGeometry.Focus
