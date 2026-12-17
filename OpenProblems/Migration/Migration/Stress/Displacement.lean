import Migration.Stress.Radial

/-! Outward displacement, time needed for migration and integrated curvature. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

theorem shorten {t : ℝ} (ht : t ∈ Ioc 0 S) : Flow m t := by
  have c : Icc (0:ℝ) t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have o : Ioo (0:ℝ) t ⊆ Ioo 0 S := Ioo_subset_Ioo le_rfl ht.2
  exact ⟨ht.1,fun u hu => h.pos u (c hu),fun u hu => h.unit u (c hu),
    fun u hu => h.closed u (c hu),fun u hu => h.pk u (c hu),fun u hu => h.pv u (c hu),
    h.cx,h.cT,h.ck,h.cF,h.cv,h.cL,h.cLt,h.ckt,h.cspin,
    fun u hu => h.cFss u (c hu),fun u hu => h.dx u (c hu),fun u hu => h.dv u (c hu),
    fun u hu => h.df u (c hu),fun u hu => h.df' u (c hu),fun u hu => h.dl u (o hu),
    fun u hu => h.dT u (o hu),fun u hu => h.dK u (o hu),fun u hu => h.free u (o hu)⟩

theorem curvature_bound {t : ℝ} (ht : t ∈ Icc 0 S) (s : ℝ) :
    |m.K t s|^6 ≤ 24*m.energy t*m.diss t := (h.loop ht).closed s

theorem integrated {y : ℝ → ℝ} (cy : Continuous y)
    (hy : ∀ t ∈ Ioo 0 S, ∃ s, y t ≤ m.K t s^2) :
    (∫ t in (0:ℝ)..S, y t)^3 ≤ 12*S^2*(m.energy 0^2-m.energy S^2) := by
  simpa only [sub_zero,Motion.energy] using integrated_peak (p:=m.p) (L:=m.L)
    h.dur.le (fun _ ht => h.loop (Ioo_subset_Icc_self ht)) h.cE.continuousOn
    (fun _ ht => h.energy_law ht) cy hy

/-- To reach a specific point z at positive time the initial weighted
bending energy or nearby arclength must be large. -/
theorem avoidance {a : ℝ} (ha : 0 < a) (z : ℂ)
    (ts : 100000*S*a^4 ≤ 1) (small : 160*(m.track (m.ball a z)).Y a 0 ≤ a)
    {t : ℝ} (ht : t ∈ Ioc 0 S) (s : ℝ) : m.γ t s ≠ z := by
  intro e
  have c := ((h.radial_watch ha z).balance.restrict ht.1 ht.2).no_contact
    (by linarith only [ts,mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ a^4 by positivity)]) small s
  change radial a (m.γ t s-z) < 1 at c
  rw [e,sub_self,radial_zero] at c
  exact lt_irrefl _ c

theorem avoid_by_bending {a : ℝ} (ha : 0 < a) (z : ℂ)
    (ts : 100000*S*a^4 ≤ 1)
    (gap : ∀ r, 2 ≤ a*‖m.γ 0 r-z‖)
    (small : 160*(m.ball a z 0).P (m.p 0) (m.L 0) ≤ a)
    {t : ℝ} (ht : t ∈ Ioc 0 S) (s : ℝ) : m.γ t s ≠ z := by
  refine h.avoidance ha z ts ?_ ht s
  have e : (m.track (m.ball a z)).J 0 = 0 := by
    apply Balance.empty
    intro r
    change radial a (m.γ 0 r-z) ≤ 1/2
    linarith only [radial_distance a (m.γ 0 r-z),
      mul_le_mul_of_nonneg_right (gap r) (radial_pos a (m.γ 0 r-z)).le]
  unfold Track.Y
  rw [e,mul_zero,add_zero]
  exact small

/-- A lower bound on the initial distance of a final point costs E(0)S
in cubic units. No dependence on initial length or a logarithm. -/
theorem travel {r : ℝ} (hr : 0 < r) {s : ℝ} (far : ∀ y, r ≤ ‖m.γ 0 y-m.γ S s‖) :
    r^3 ≤ 16000000*S*m.energy 0 := by
  apply radius_test h.dur hr
  intro a ha
  let z := m.γ S s
  refine ⟨m.track (m.ball a z),(h.radial_watch ha z).balance,rfl,?_,s,?_⟩
  · intro y
    change a*r*radial a (m.γ 0 y-z) ≤ 1
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (far y) ha.le)
      (radial_pos a (m.γ 0 y-z)).le) (radial_distance a _)
  · change radial a (z-z) = 1
    rw [sub_self,radial_zero]

end Flow

end

section

open Real MeasureTheory
open scoped Interval

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

/-- A point on any later slice is close to some point of the initial
image. No identification by the same parameter is intended. -/
theorem outward {t : ℝ} (ht : t ∈ Ioc 0 S) (s : ℝ) :
    ∃ y ∈ Icc 0 (m.L 0), ‖m.γ t s-m.γ 0 y‖^3 ≤ 16000000*t*m.energy 0 := by
  let z := m.γ t s
  let f := fun y => ‖m.γ 0 y-z‖
  have c : Continuous f :=
    ((h.cx.comp (continuous_const.prodMk continuous_id)).sub (continuous_const (y:=z))).norm
  have l := h.pos 0 ⟨le_rfl,h.dur.le⟩
  obtain ⟨y,hy,g⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l.le) c.continuousOn
  refine ⟨y,hy,?_⟩
  rw [norm_sub_rev]
  change f y^3 ≤ _
  have nn : 0 ≤ f y := norm_nonneg _
  rcases nn.eq_or_lt with e | e
  · rw [← e,zero_pow (by decide : 3≠0)]
    have en : 0 ≤ m.energy 0 := (h.loop ⟨le_rfl,h.dur.le⟩).E
    exact mul_nonneg (mul_nonneg (by norm_num) ht.1.le) en
  apply (h.shorten ht).travel (s:=s) e
  intro r
  let n : ℤ := ⌊r/m.L 0⌋
  have a : (n:ℝ)*m.L 0 ≤ r := (le_div_iff₀ l).mp (Int.floor_le (r/m.L 0))
  have b : r < ((n:ℝ)+1)*m.L 0 := (div_lt_iff₀ l).mp (Int.lt_floor_add_one (r/m.L 0))
  have w : r-n • m.L 0 ∈ Icc 0 (m.L 0) := by
    rw [zsmul_eq_mul]
    exact ⟨sub_nonneg.mpr a,by linarith only [b]⟩
  have u : f y ≤ f (r-n • m.L 0) := g w
  dsimp only [f] at u
  rw [(h.closed 0 ⟨le_rfl,h.dur.le⟩).sub_zsmul_eq n] at u
  exact u

/-- Any unit direction. One point beyond the initial support suffices. -/
theorem support {t : ℝ} (ht : t ∈ Ioc 0 S) {v : ℂ} (hv : ‖v‖ = 1)
    {g : ℝ} (hg : 0 ≤ g) {s : ℝ}
    (sep : ∀ r ∈ Icc 0 (m.L 0), g ≤ inner ℝ v (m.γ t s)-inner ℝ v (m.γ 0 r)) :
    g^3 ≤ 16000000*t*m.energy 0 := by
  obtain ⟨y,hy,e⟩ := h.outward ht s
  have q := sep y hy
  rw [← inner_sub_right] at q
  have b := abs_real_inner_le_norm v (m.γ t s-m.γ 0 y)
  rw [hv,one_mul] at b
  exact (pow_le_pow_left₀ hg ((q.trans (le_abs_self _)).trans b) 3).trans e

/-- A scale-invariant necessary condition for a migration gap of B times
the initial length. -/
theorem migration_time {v : ℂ} (hv : ‖v‖ = 1) {B : ℝ} (hb : 0 ≤ B)
    (sep : ∀ s ∈ Icc 0 (m.L S), ∀ r ∈ Icc 0 (m.L 0),
      B*m.L 0 ≤ inner ℝ v (m.γ S s)-inner ℝ v (m.γ 0 r)) :
    B^3*m.L 0^4 ≤ 8000000*S*(2*m.energy 0*m.L 0) := by
  have l := h.pos 0 ⟨le_rfl,h.dur.le⟩
  have e := h.support ⟨h.dur,le_rfl⟩ hv (mul_nonneg hb l.le) (sep 0
    ⟨le_rfl,(h.pos S ⟨h.dur.le,le_rfl⟩).le⟩)
  linarith only [mul_le_mul_of_nonneg_right e l.le]

end Flow

def Motion.peakSq (m : Motion) (t : ℝ) :=
  sSup ((fun q => mat m.L m.K t q^2) '' Icc (0:ℝ) 1)

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

theorem peak_continuous : Continuous m.peakSq :=
  isCompact_Icc.continuous_sSup (f:=fun t q => mat m.L m.K t q^2)
    ((joint_mat h.cL h.ck).pow 2)

theorem time_integral :
    (∫ t in (0:ℝ)..S, m.peakSq t)^3 ≤
      12*S^2*(m.energy 0^2-m.energy S^2) := by
  apply h.integrated h.peak_continuous
  intro t _
  have c : Continuous (fun q => mat m.L m.K t q^2) :=
    ((joint_mat h.cL h.ck).comp (continuous_const.prodMk continuous_id)).pow 2
  obtain ⟨q,_,e⟩ := isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr
    (by norm_num : (0:ℝ) ≤ 1)) c.continuousOn
  exact ⟨q*m.L t,e.le⟩

end Flow

end

section

open Real MeasureTheory
open scoped Interval

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

/-- The initial curvature need not be small. Only its inverse-cube
moment about the target point occurs in this certificate. -/
theorem inverse_cube (z : ℂ)
    (far : ∀ s, 1600000*S ≤ ‖m.γ 0 s-z‖^4)
    (thin : 8000000*S*(∫ s in (0:ℝ)..m.L 0, m.K 0 s^2/‖m.γ 0 s-z‖^3) ≤ 1)
    {t : ℝ} (ht : t ∈ Ioc 0 S) (s : ℝ) : m.γ t s ≠ z := by
  have sp := h.dur
  let a := Real.sqrt (Real.sqrt (1/(100000*S)))
  have ha : 0 < a := by unfold a; positivity
  have eq : 100000*S*a^4 = 1 := by
    rw [show a^4=(a^2)^2 by ring]
    unfold a
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  let d := fun r => ‖m.γ 0 r-z‖
  have cd : Continuous d :=
    ((h.cx.comp (continuous_const.prodMk continuous_id)).sub (continuous_const (y:=z))).norm
  have gap (r : ℝ) : 2 ≤ a*d r := by
    by_contra! b
    have n : 0 ≤ d r := norm_nonneg _
    have e := pow_lt_pow_left₀ b (mul_nonneg ha.le n) (by decide : 4 ≠ 0)
    rw [mul_pow] at e
    have g : 1600000*S ≤ d r^4 := far r
    linarith only [e,eq,mul_le_mul_of_nonneg_left g (pow_pos ha 4).le]
  have dn (r : ℝ) : d r ≠ 0 := by
    intro e
    have q := gap r
    rw [e,mul_zero] at q
    norm_num at q
  have z₀ := h.ball_valid ⟨le_rfl,sp.le⟩ ha z
  let f := fun r => m.K 0 r^2/d r^3
  let g := fun r => (m.ball a z 0).W r*m.K 0 r^2
  have cf : Continuous f := ((m.p 0).ck.pow 2).div (cd.pow 3) (fun r => pow_ne_zero _ (dn r))
  have cg : Continuous g := z₀.cW.mul ((m.p 0).ck.pow 2)
  have e : a^3*(∫ r in (0:ℝ)..m.L 0, g r) ≤ ∫ r in (0:ℝ)..m.L 0, f r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on z₀.pos.le ((cg.const_mul _).intervalIntegrable ..)
      (cf.intervalIntegrable ..)
    intro r _
    have n : 0 < d r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (dn r))
    have p : a*d r*(m.ball a z 0).u r ≤ 1 := radial_distance _ _
    have v := pow_le_pow_left₀ (mul_nonneg (mul_pos ha n).le (z₀.u_pos r).le) p 3
    change a^3*((m.ball a z 0).u r^3*m.K 0 r^2) ≤ m.K 0 r^2/d r^3
    rw [le_div_iff₀ (pow_pos n 3)]
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (m.K 0 r))]
  have b : 8000000*S*(∫ r in (0:ℝ)..m.L 0, f r) ≤ 1 := thin
  refine h.avoid_by_bending ha z eq.le gap ?_ ht s
  change 160*((∫ r in (0:ℝ)..m.L 0, g r)/2) ≤ a
  apply le_of_mul_le_mul_left _ (show 0 < S*a^3 by positivity)
  linarith only [b,eq,mul_le_mul_of_nonneg_left e sp.le]

end Flow

end

end MigrationGeometry.Stress
