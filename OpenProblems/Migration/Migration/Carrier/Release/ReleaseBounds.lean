import Migration.Carrier.Release.PhysicalTrace
import Migration.Carrier.Orbit.ExactBackground

/-! # Derivative identification and uniform estimates for the localized winding -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)

structure Range (A B a b : ℝ) (N : ℤ) (δ r : ℝ) : Prop where
  n : 0 < N
  scale : (N:ℝ)⁻¹ ∈ Icc (-δ) δ
  small : |r| ≤ 1/4
  past : b ≤ 0
  clock : Clock A B a b (TwoModes.rate N)

variable (g : Range A B a b N δ r)
include g

theorem Range.time (p : t ∈ Icc a b) : t ≤ 0 := p.2.trans g.past
theorem Range.slow (p : t ∈ Icc a b) : slowTime (N:ℝ)⁻¹ t ∈ Icc A B := g.clock.range t p
theorem Range.site (p : t ∈ Icc a b) : 0 + slowTime (N:ℝ)⁻¹ t ∈ Icc A B := by
  rw [zero_add]
  exact g.slow p

def path (g : Range A B a b N δ r) : C(Icc a b,block (Icc A B) δ) where
  toFun t := ⟨(node (N:ℝ)⁻¹ r t 0).1,
    in_block g.small g.scale (g.time t.property) (g.slow t.property) _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro t
    have v := (window_d (g.time t.property)).continuousAt.comp
      (x:=t) (f:=Subtype.val) continuousAt_subtype_val
    exact continuousAt_const.prodMk (continuousAt_const.prodMk
      (v.prodMk (continuousAt_const.mul continuousAt_subtype_val)))

omit g
def read (H : ℝ → ℝ → ℂ) : Field a b := fun y => H y.1 y.2

include h in
theorem Pattern.localized (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r →
      Local N j (read (a:=a) (b:=b) (trace (N:ℝ)⁻¹ r F)) (r^2*C) := by
  obtain ⟨C,l,m⟩ := h.family.localized (block_compact isCompact_Icc δ) j
  refine ⟨C,l,?_⟩
  intro a b N r q
  have e := m q.clock.le q.past (path q) q.n ((r^2:ℝ):ℂ)
    (read (a:=a) (b:=b) (trace (N:ℝ)⁻¹ r F)) (by
      intro z
      simp only [read,trace,coeffTime,node,path,weightTime,ContinuousMap.coe_mk,
        Complex.ofReal_mul]
      ring)
  simpa only [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] using e

end

/-! ## The long-period release is a smooth admissible motion -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

include g

theorem Range.member (p : t ∈ Icc a b) (x : ℝ) :
    (node (N:ℝ)⁻¹ r t x).1 ∈ block (Icc A B) δ :=
  in_block g.small g.scale (g.time p) (g.slow p) x

include h

theorem trace_time (p : t ∈ Icc a b) (x : ℝ) :
    HasDerivAt (fun s => trace (N:ℝ)⁻¹ r F s x)
      (trace (N:ℝ)⁻¹ r (alongTime F) t x) t := by
  rw [← physical_scan,← physical_scan]
  exact scan_t h g.small g.scale (g.site p) (g.time p) _ _

theorem trace_space (p : t ∈ Icc a b) (m : ℕ) :
    iteratedDeriv m (trace (N:ℝ)⁻¹ r F t) =
      trace (N:ℝ)⁻¹ r (alongSpace^[m] F) t := by
  rw [← physical_scan,← physical_scan]
  exact scan_all h g.small g.scale (g.site p) (g.time p) _ _

theorem trace_fields (p : t ∈ Icc a b) (x : ℝ) :
    fields (trace (N:ℝ)⁻¹ r F) t x =
      coeffTime r t • jetFields F (node (N:ℝ)⁻¹ r t x) := by
  rw [← physical_scan,scan_fields h g.small g.scale (g.site p) (g.time p)]
  simp only [site,node,zero_add]

theorem trace_smooth (p : t ∈ Icc a b) :
    ContDiff ℝ ∞ (trace (N:ℝ)⁻¹ r F t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have k : ContDiffAt ℝ ∞ (node (N:ℝ)⁻¹ r t) x :=
    contDiffAt_const.prodMk ((contDiffAt_const.mul contDiffAt_id).prodMk contDiffAt_id)
  exact contDiffAt_const.mul ((h.reg _ (g.member p x)).comp x k)

theorem trace_period :
    Function.Periodic (trace (N:ℝ)⁻¹ r F t) ((N:ℝ)*(2*π)) := by
  intro x
  let q := (node (N:ℝ)⁻¹ r t x).1
  have v : Function.Periodic (fun u => F (q,(N:ℝ)⁻¹*x,u)) (2*π) :=
    h.fast_eq q _
  have a := g.n
  have i : (N:ℝ)⁻¹*(x+N*(2*π)) = (N:ℝ)⁻¹*x+2*π := by
    rw [mul_add,inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]
  unfold trace
  congr 1
  change F (q,(N:ℝ)⁻¹*(x+N*(2*π)),_) = _
  rw [i,h.slow_eq]
  exact v.int_mul N x

theorem trace_motion : Orbit.Motion N a b (trace (N:ℝ)⁻¹ r F) :=
  ⟨fun _ _ => trace_period h g,
    fun _ p => Reconstruction.Fourth.finite (trace_smooth h g (Ioo_subset_Icc_self p)) 4,
    fun _ p x => (trace_time h g (Ioo_subset_Icc_self p) x).differentiableAt⟩

end

/-! ## The first bound in (12.4) for any fixed Fourier weight -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

theorem Local.add {f h : Field a b} {K L : ℝ}
    (p : Local N j f K) (s : Local N j h L) : Local N j (f+h) (K+L) :=
  ⟨p.sup.add s.sup,p.integral.add s.integral⟩

include d w in
theorem release_bounds (δ : ℝ) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r →
      let H := release D Y (N:ℝ)⁻¹ r
      Orbit.Motion N a b H ∧
      Local N (j+4) (read (a:=a) (b:=b) H) (r^2*C) ∧
      Local N j (read (a:=a) (b:=b) (dt H)) (r^2*C) := by
  have l := height_pattern D d w δ
  obtain ⟨C,v,u⟩ := l.localized (j+4)
  obtain ⟨E,i,k⟩ := l.temporal.localized j
  refine ⟨C+E,by positivity,?_⟩
  intro a b N r q H
  have e : read (a:=a) (b:=b) (dt H) = read (trace (N:ℝ)⁻¹ r (alongTime (height D Y))) :=
    funext fun z => (trace_time l q z.1.property z.2).deriv
  rw [e]
  exact ⟨trace_motion l q,(u q).enlarge
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right i) (sq_nonneg _)),
    (k q).enlarge (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left v) (sq_nonneg _))⟩

include d w in
theorem release_space (δ : ℝ) (j n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r →
      Local N j (read (a:=a) (b:=b) (fun t => iteratedDeriv n (release D Y (N:ℝ)⁻¹ r t)))
        (r^2*C) := by
  have l := height_pattern D d w δ
  obtain ⟨C,v,u⟩ := (l.repeat_space n).localized j
  refine ⟨C,v,?_⟩
  intro a b N r q
  have e : read (a:=a) (b:=b) (fun t => iteratedDeriv n (release D Y (N:ℝ)⁻¹ r t)) =
      read (trace (N:ℝ)⁻¹ r (alongSpace^[n] (height D Y))) :=
    funext fun z => congrFun (trace_space l q z.1.property n) z.2
  rw [e]
  exact u q

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.Pattern.localized
#print axioms MigrationGeometry.Carrier.Release.trace_fields
#print axioms MigrationGeometry.Carrier.Release.trace_motion
#print axioms MigrationGeometry.Carrier.Release.release_bounds
#print axioms MigrationGeometry.Carrier.Release.release_space
