import LemniscateSpectrum.Boundary

/-! The clipped real eigenvalue and its continuous positive factor. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Cell
variable {P : ℝ} {C : Cell P} {z : Circle} {x y : ℝ}

theorem delta_lt (r : C.Root z x)
    (hy : -(1/4) < y) (t : y < x) : C.delta z y < 0 := by
  obtain ⟨X,s,j⟩ := r
  exact s.left (C.probe_ok z (by linarith : -(7/2) < y)) z.norm_coe j
    (by linarith) (by linarith) t

theorem delta_gt (r : C.Root z x) (hx : -(1/4) < x)
    (t : x < y) : 0 < C.delta z y := by
  obtain ⟨X,s,j⟩ := r
  exact s.right (C.probe_ok z (by linarith : -(7/2) < y)) z.norm_coe j
    (by linarith) (by linarith) t

theorem single (r : C.Root z x) (s : C.Root z y)
    (hx : -(1/4) < x) (hy : -(1/4) < y) : x = y := by
  have k := (C.zero_iff z (by linarith : -(7/2) < y)).mpr s
  exact le_antisymm (le_of_not_gt fun h => (delta_lt r hy h).ne k)
    (le_of_not_gt fun h => (delta_gt r hx h).ne' k)

theorem delta_on (C : Cell P) (z : Circle) (hx : -(1/4) < x) :
    ContinuousOn (C.delta z) (Icc x 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact C.delta_continuous (z:=fun _ => z) (a:=fun t : Icc x 0 => t.val)
    continuous_const continuous_subtype_val (fun t => lt_of_lt_of_le (by linarith) t.property.1)

theorem delta_at (C : Cell P) (hx : -(1/4) < x) :
    Continuous (fun z => C.delta z x) :=
  C.delta_continuous continuous_id continuous_const (fun _ => by linarith)

end Cell

namespace Profile
variable {P : ℝ} (Q : Profile P) (z : Circle)

theorem delta_nonneg : 0 ≤ Q.cell.delta z 0 := by
  obtain ⟨c,h,l⟩ := Q.lower
  rw [Cell.delta_identity,zero_mul,add_zero]
  exact (mul_nonneg h.le (sq_nonneg _)).trans (l z)

/-- The scalar function has a zero in the indicated real segment. -/
theorem locate {x : ℝ} (hx : -(1/4) < x) (s : x ≤ 0) (n : Q.cell.delta z x ≤ 0) :
    ∃ t : ℝ, -(1/4) < t ∧ Q.cell.Root z t := by
  obtain ⟨t,k,v⟩ := intermediate_value_Icc s (Q.cell.delta_on z hx)
    (show (0:ℝ) ∈ _ from ⟨n,Q.delta_nonneg z⟩)
  have h := hx.trans_le k.1
  exact ⟨t,h,(Q.cell.zero_iff z (by linarith)).mp v⟩

/-- The only possible eigenvalue above -1/4, clipped at -1/4. -/
def band : ℝ := by
  classical
  exact if h : ∃ x : ℝ, -(1/4) < x ∧ Q.cell.Root z x then h.choose else -(1/4)

theorem band_cases :
    (-(1/4) < Q.band z ∧ Q.cell.Root z (Q.band z)) ∨
    (Q.band z = -(1/4) ∧ ∀ x : ℝ, -(1/4) < x → ¬ Q.cell.Root z x) := by
  unfold band
  split
  · next h => exact Or.inl h.choose_spec
  · next h => exact Or.inr ⟨rfl, fun x e b => h ⟨x,e,b⟩⟩

end Profile

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P) (z : Circle)

theorem band_mem : Q.band z ∈ Icc (-(1/4)) 0 := by
  rcases Q.band_cases z with ⟨h,r⟩ | ⟨h,_⟩
  · exact ⟨h.le,Q.upper z r⟩
  · rw [h]; constructor <;> norm_num

theorem band_root (p : -(1/4) < Q.band z) : Q.cell.Root z (Q.band z) :=
  ((Q.band_cases z).resolve_right (fun e => p.ne' e.1)).2

theorem band_eq {x : ℝ} (r : Q.cell.Root z x) (h : -(1/4) < x) : Q.band z = x := by
  obtain ⟨u,p⟩ := (Q.band_cases z).resolve_right (fun e => e.2 x h r)
  exact Cell.single p r u h

theorem band_zero : Q.band z = 0 ↔ z = 1 := by
  have h := Q.zero_root z
  rw [← Complex.ofReal_zero] at h
  constructor
  · intro e
    have r := Q.band_root z (by rw [e];norm_num)
    rw [e] at r
    exact h.mp r
  · exact fun e => Q.band_eq z (h.mpr e) (by norm_num)

theorem band_lt {x : ℝ} (p : -(1/4) < x) (h : x ≤ 0) :
    Q.band z < x ↔ 0 < Q.cell.delta z x := by
  rcases Q.band_cases z with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨Cell.delta_gt b a,fun d => ?_⟩
    rcases lt_trichotomy (Q.band z) x with e|e|e
    · exact e
    · rw [e] at b
      exact False.elim (d.ne' ((Q.cell.zero_iff z (by linarith)).mpr b))
    · exact False.elim (d.not_ge (Cell.delta_lt b p e).le)
  · rw [a]
    refine ⟨fun _ => ?_,fun _ => p⟩
    by_contra! n
    obtain ⟨r,g,f⟩ := Q.locate z p h n
    exact b r g f

theorem lt_band {x : ℝ} (p : -(1/4) < x) (h : x ≤ 0) :
    x < Q.band z ↔ Q.cell.delta z x < 0 := by
  constructor
  · exact fun e => Cell.delta_lt (Q.band_root z (p.trans e)) p e
  · intro n
    obtain ⟨r,g,f⟩ := Q.locate z p h n.le
    rw [Q.band_eq z f g]
    rcases lt_trichotomy x r with e|e|e
    · exact e
    · rw [← e] at f
      exact False.elim (n.ne ((Q.cell.zero_iff z (by linarith)).mpr f))
    · exact False.elim (n.not_ge (Cell.delta_gt f g e).le)

theorem band_cont : Continuous Q.band := by
  refine continuous_iff_continuousAt.mpr (fun z => tendsto_order.mpr ⟨?_,?_⟩)
  · intro x hx
    by_cases h : x < -(1/4)
    · exact Eventually.of_forall fun w => h.trans_le (Q.band_mem w).1
    obtain ⟨y,v,b⟩ := exists_between hx
    have p : -(1/4) < y := (not_lt.mp h).trans_lt v
    have k := (b.trans_le (Q.band_mem z).2).le
    have d := (Q.lt_band z p k).mp b
    have m := (Q.cell.delta_at p).continuousAt.eventually_lt continuousAt_const d
    exact m.mono fun w u => v.trans ((Q.lt_band w p k).mpr u)
  · intro x hx
    by_cases h : 0 < x
    · exact Eventually.of_forall fun w => ((Q.band_mem w).2).trans_lt h
    have p := ((Q.band_mem z).1).trans_lt hx
    have d := (Q.band_lt z p (not_lt.mp h)).mp hx
    have m := continuousAt_const.eventually_lt (Q.cell.delta_at p).continuousAt d
    exact m.mono fun w u => (Q.band_lt w p (not_lt.mp h)).mpr u

end Profile

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P)

theorem band_one : Q.band 1 = 0 := (Q.band_zero 1).mpr rfl

theorem active : ∀ᶠ z : Circle in 𝓝 1, -(1/4) < Q.band z :=
  continuousAt_const.eventually_lt Q.band_cont.continuousAt (by rw [Q.band_one]; norm_num)

theorem near_mode : ∀ᶠ z : Circle in 𝓝 1, Q.cell.Mode z (Q.band z) := by
  filter_upwards [Q.active] with z hz
  exact (Q.cell.root_iff z.norm_coe (by rw [Complex.ofReal_re]; linarith)).mp (Q.band_root z hz)

theorem edge {z : Circle} {w : ℂ} (r : Q.cell.Mode z w) (h : -(1/4) < w.re) :
    w = (Q.band z : ℂ) := by
  have e := (Q.cell.root_iff z.norm_coe (show -(7/2) < w.re by linarith)).mpr r
  have t := e.real z.norm_coe h
  have m : Q.cell.Root z w.re := t.symm ▸ e
  rw [Q.band_eq z m h,t]

theorem edge_le {z : Circle} {w : ℂ} (r : Q.cell.Mode z w) : w.re ≤ Q.band z := by
  rcases le_or_gt w.re (-(1/4)) with e|e
  · exact e.trans (Q.band_mem z).1
  · rw [Q.edge r e,Complex.ofReal_re]

/-- The coefficient is defined by two forced, regular boundary problems on a single cell. -/
def diffusion : ℝ := (Q.paired.some.multiplier 1).re / Q.cell.slope 1 0

theorem diffusion_pos : 0 < Q.diffusion :=
  div_pos (Q.paired.some.multiplier_pos 1) Q.cell.transverse

theorem balance {z : Circle} (h : -(1/4) < Q.band z) :
    -Q.band z * Q.cell.slope z (Q.band z) =
      (Q.paired.some.multiplier z).re * ‖(z:ℂ)-1‖^2 := by
  have c := (Q.cell.zero_iff z (by linarith : -(7/2) < Q.band z)).mpr (Q.band_root z h)
  rw [Cell.delta_identity,Q.paired.some.jump_zero,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at c
  nlinarith

theorem slope_band : Continuous (fun z => Q.cell.slope z (Q.band z)) :=
  Q.cell.slope_continuous continuous_id Q.band_cont
    (fun z => lt_of_lt_of_le (by norm_num) (Q.band_mem z).1)

/-- A continuous positive factor on the entire unit circle. -/
def factor (z : Circle) : ℝ := by
  classical
  exact if z = 1 then Q.diffusion else -Q.band z / ‖(z:ℂ)-1‖^2

theorem factor_one : Q.factor 1 = Q.diffusion := by simp [factor]

theorem factor_pos (z : Circle) : 0 < Q.factor z := by
  by_cases h : z = 1
  · rw [h,Q.factor_one];exact Q.diffusion_pos
  · rw [factor,if_neg h]
    have v := lt_of_le_of_ne (Q.band_mem z).2 ((Q.band_zero z).not.mpr h)
    exact div_pos (neg_pos.mpr v) (phase_sq h)

theorem factor_eq (z : Circle) : Q.factor z * ‖(z:ℂ)-1‖^2 = -Q.band z := by
  by_cases h : z = 1
  · simp [h,Q.band_one]
  · rw [factor,if_neg h,div_mul_cancel₀ _ (phase_sq h).ne']

end Profile

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P)

theorem factor_at_one : ContinuousAt Q.factor 1 := by
  have k : Q.cell.slope 1 (Q.band 1) ≠ 0 := by rw [Q.band_one]; exact Q.cell.transverse.ne'
  have c := Complex.continuous_re.comp Q.paired.some.multiplier_cont
  apply (c.continuousAt.div₀ Q.slope_band.continuousAt k).congr
  filter_upwards [Q.active,Q.slope_band.continuousAt.eventually_ne k] with z h n
  change (Q.paired.some.multiplier z).re / Q.cell.slope z (Q.band z) = Q.factor z
  by_cases e : z = 1
  · rw [e,Q.factor_one,Q.band_one,diffusion]
  · rw [factor,if_neg e]
    exact (div_eq_div_iff n (phase_sq e).ne').mpr (Q.balance h).symm

theorem factor_cont : Continuous Q.factor := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases e : z = 1
  · rw [e]; exact Q.factor_at_one
  have c : Continuous (fun w : Circle => ‖(w:ℂ)-1‖^2) :=
    (phase_cont.sub continuous_const).norm.pow 2
  apply (Q.band_cont.neg.continuousAt.div₀ c.continuousAt (phase_sq e).ne').congr
  filter_upwards [continuousAt_id.eventually_ne e] with w hw
  exact (if_neg (show w ≠ 1 from hw)).symm

theorem bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Circle,
      c * ‖(z:ℂ)-1‖^2 ≤ - Q.band z ∧ - Q.band z ≤ C * ‖(z:ℂ)-1‖^2 := by
  obtain ⟨a,_,u⟩ := isCompact_univ.exists_isMinOn univ_nonempty Q.factor_cont.continuousOn
  obtain ⟨b,_,v⟩ := isCompact_univ.exists_isMaxOn univ_nonempty Q.factor_cont.continuousOn
  refine ⟨_,_,Q.factor_pos a,Q.factor_pos b,fun z => ?_⟩
  rw [←Q.factor_eq z]
  exact ⟨mul_le_mul_of_nonneg_right (u (mem_univ z)) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (v (mem_univ z)) (sq_nonneg _)⟩

/-- A scalar function on the full circle describes the entire spectrum
in the open half-plane. The threshold itself is not claimed as a mode. -/
theorem dispersion (z : Circle) (w : ℂ) (h : -(1/4) < w.re) :
    Q.cell.Mode z w ↔ w = ((-(Q.factor z * ‖(z:ℂ)-1‖^2):ℝ):ℂ) := by
  rw [Q.factor_eq,neg_neg]
  refine ⟨fun r => Q.edge r h,fun e => ?_⟩
  rw [e,Complex.ofReal_re] at h
  rw [e]
  exact (Q.cell.root_iff z.norm_coe (by rw [Complex.ofReal_re];linarith)).mp (Q.band_root z h)

theorem quadratic_limit :
    Tendsto (fun z : Circle => -Q.band z / ‖(z:ℂ)-1‖^2) (𝓝[≠] 1) (𝓝 Q.diffusion) := by
  rw [← Q.factor_one]
  apply (Q.factor_at_one.continuousWithinAt (s:={(1:Circle)}ᶜ)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [factor,if_neg (show w ≠ 1 from hw)]

end Profile

end

end LemniscateSpectrum
