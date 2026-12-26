import SolitonClassification.Excess.ChordDirection

/-! # Uniform length windows for primitivity and winding -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section
variable {p : Profile} {P : ℕ → Profile} {C s t x y : ℝ} {E : ℂ}

variable {Y W : ℝ → ℂ}
namespace Period

theorem spread (i : 0<s) (j : s≤halfTime) :
    ∃ n : ℕ, (n:ℝ)*s∈Icc (halfTime/2) halfTime := by
  by_cases h : halfTime/2≤s
  · exact ⟨1,by simpa using (show s∈Icc (halfTime/2) halfTime from ⟨h,j⟩)⟩
  refine ⟨⌈halfTime/2/s⌉₊,(div_le_iff₀ i).mp (Nat.le_ceil _),?_⟩
  have a := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (show 0≤halfTime/2/s from div_nonneg (div_nonneg half_pos.le (by norm_num)) i.le)) i
  rw [add_mul,div_mul_cancel₀ _ i.ne'] at a
  linarith only [a,lt_of_not_ge h]

theorem short_lap (j : p.length<4*halfTime) (v : 0<t)
    (w : Function.Periodic p.X t) (u : t≤p.c.period/2) :
    ∃ x∈Icc (halfTime/2) halfTime, p.slow.Y x=p.slow.Y (-x) := by
  let s := t/(2*p.A)
  have a : 0<2*p.A := mul_pos (by norm_num) p.Ap
  have b : 0<s := div_pos v a
  rw [Profile.length,div_lt_iff₀ p.Ap] at j
  have z : s≤halfTime := (div_le_iff₀ a).mpr (by linarith only [u,j])
  obtain ⟨n,h⟩ := spread b z
  refine ⟨n*s,h,?_⟩
  have k : p.arcAt (n*s)=p.arcAt (-(n*s))+n*t := by
    have r := p.Ap
    unfold Profile.arcAt s
    field_simp
    ring
  change p.X (p.arcAt _)/p.A=p.X (p.arcAt _)/p.A
  rw [k,w.nat_mul n _]

theorem separate (g : Short P Y W) :
    ∀ᶠ n in atTop, ∀ x∈Icc (halfTime/2) halfTime, (P n).slow.Y x≠(P n).slow.Y (-x) := by
  apply on_intervals tendsto_const_nhds tendsto_const_nhds
  intro φ j t v y _ k
  have b : 0<t := (_root_.half_pos half_pos).trans_le v.1
  have l : Y t ≠ Y (-t) := by
    rw [g.straight.central ⟨(neg_nonpos.mpr half_pos.le).trans b.le,v.2⟩,
      g.straight.central ⟨neg_le_neg v.2,(neg_nonpos.mpr b.le).trans half_pos.le⟩]
    intro h
    have m := Complex.ofReal_injective (mul_right_cancel₀
      (norm_ne_zero_iff.mp (g.peak.trans_ne one_ne_zero)) h)
    linarith only [m,mul_pos b γ_pos]
  have m := ((g.conv.pos t).comp (j.prodMk k)).sub ((g.conv.pos (-t)).comp (j.prodMk k.neg))
  simp only [Function.comp_def] at m
  exact (m.eventually_ne (sub_ne_zero.mpr l)).mono fun _ h => sub_ne_zero.mp h

end Period

end

/-! ## All leading minimizers are eventually primitive, with no winding hypothesis -/

section
variable {p : Profile} {P : ℕ → Profile} {C s t x y : ℝ} {E : ℂ}

theorem Critical.primitive (g : Critical P) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0<t → Function.Periodic (P n).X t → (P n).c.period≤t := by
  by_contra! h
  obtain ⟨φ,i,k⟩ := frequently_iff_seq_forall.mp h
  let Q := P ∘ φ
  have v := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp
    (g.high.comp i)).congr (fun n => (Q n).A_sq)
  obtain ⟨ψ,j,Y,W,m⟩ := Profile.compact (p:=Q) v
  have u : Short (Q ∘ ψ) Y W := ⟨m,g.leading.comp (i.comp j.tendsto_atTop)⟩
  obtain ⟨n,a,b⟩ := ((u.length.eventually_lt_const length_gap).and (Period.separate u)).exists
  let p := Q (ψ n)
  have y (r : ℝ) (d : 0<r) (e : Function.Periodic p.X r) : p.c.period/2<r := by
    by_contra! l
    obtain ⟨x,hx,w⟩ := Period.short_lap (p:=p) a d e l
    exact b x hx w
  obtain ⟨r,d,e,l⟩ := k (ψ n)
  have c : Function.Periodic p.X p.c.period := p.c.lowBendingCurve.curve_periodic
  have w := y _ (sub_pos.mpr l) (c.sub_period e)
  change p.c.period/2 < p.c.period-r at w
  linarith only [w,y r d e]

theorem Vanishing.primitive (g : Vanishing P) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0<t → Function.Periodic (P n).X t → (P n).c.period≤t :=
  g.critical.primitive

end

/-! ## From a sequence theorem to a fixed positive length window -/

section
variable {p : Profile} {P : ℕ → Profile} {C s t x y : ℝ} {E : ℂ}

theorem high_above (l : Tendsto (fun n => (P n).A) atTop atTop) :
    ∀ᶠ n in atTop, 0<physical (P n) ∧ minLength<(P n).length := by
  obtain ⟨R,u⟩ := logarithmic_lower coefficient_pos
  have i := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp l).congr (fun n => (P n).A_sq)
  filter_upwards [i.eventually_ge_atTop R] with n j
  have h := u (P n) j
  rw [zero_mul,add_zero] at h
  exact ⟨sub_pos.mpr ((lt_div_iff₀ (P n).Ap).mp h),h⟩

theorem small_defect {G : Profile → ℝ} {Q : Profile → Prop}
    (b : ∀ P : ℕ → Profile, Tendsto (fun n => (P n).A) atTop atTop →
      ∀ᶠ n in atTop, 0≤G (P n))
    (k : ∀ P : ℕ → Profile, Tendsto (fun n => (P n).A) atTop atTop →
      Tendsto (G ∘ P) atTop (𝓝 0) → ∀ᶠ n in atTop, Q (P n)) :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → G p≤η → Q p := by
  by_contra! h
  choose P v u z using fun n : ℕ => h (1/(n+1)) (by positivity) n
  have i : Tendsto (fun n => (P n).A) atTop atTop := tendsto_atTop_mono v tendsto_natCast_atTop_atTop
  have l := k P i (squeeze_zero' (b P i) (Eventually.of_forall u)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,j⟩ := l.exists
  exact z n j

theorem small_excess {Q : Profile → Prop}
    (k : ∀ P : ℕ → Profile, Vanishing P → ∀ᶠ n in atTop, Q (P n)) :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → p.c.period-minLength*p.A≤η → Q p :=
  small_defect (G:=physical) (fun _ i => (high_above i).mono fun _ h => h.1.le)
    (fun P i l => k P ⟨i,l⟩)

theorem small_relative {Q : Profile → Prop}
    (k : ∀ P : ℕ → Profile, Critical P → ∀ᶠ n in atTop, Q (P n)) :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → p.length-minLength≤η → Q p := by
  refine small_defect (G:=fun p => p.length-minLength)
    (fun _ i => (high_above i).mono fun _ h => sub_nonneg.mpr h.2.le)
    (fun P i l => k P ⟨i,?_⟩)
  have m := l.add_const minLength
  simp only [Function.comp_def,sub_add_cancel,zero_add] at m
  exact m

end

/-! ## Primitivity under a relative bound and winding under an absolute bound -/

section
variable {p : Profile} {P : ℕ → Profile} {C s t x y : ℝ} {E : ℂ}

theorem primitive_window :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → p.length-minLength≤η →
      ∀ t : ℝ, 0<t → Function.Periodic p.X t → p.c.period≤t :=
  small_relative (Q:=fun p => ∀ t : ℝ, 0<t → Function.Periodic p.X t → p.c.period≤t)
    (fun _ h => h.primitive)

theorem winding_window {ε : ℝ} (v : 0<ε) :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → p.c.period-minLength*p.A≤η →
      turns p ∈ ({-1,0,1} : Set ℝ) ∧ (p.rotation=0 → p.b≠0) ∧
      |pitch p^2-cStar^2*(1-turns p ^ 2)|<ε ∧ |offset p-turns p*cStar|<ε := by
  apply small_excess
  intro P g
  have a := g.pitch_law.abs
  have b := g.offset_law.abs
  rw [abs_zero] at a b
  exact g.three.and (g.genuine.and ((a.eventually_lt_const v).and (b.eventually_lt_const v)))

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Period.short_lap
#print axioms ClosedSimilarity.Limits.Excess.Period.separate
#print axioms ClosedSimilarity.Limits.Excess.Critical.primitive
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.primitive
#print axioms ClosedSimilarity.Limits.Excess.small_excess
#print axioms ClosedSimilarity.Limits.Excess.small_relative
#print axioms ClosedSimilarity.Limits.Excess.primitive_window
#print axioms ClosedSimilarity.Limits.Excess.winding_window
