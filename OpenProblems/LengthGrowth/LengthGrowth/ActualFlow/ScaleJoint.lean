import LengthGrowth.ActualFlow.ScaleResidual
import LengthGrowth.ActualFlow.ScaleIntegral

/-! Joint continuity along arbitrary continuous length paths.  The reference
residual vanishes on a neighborhood of the moving endpoint and beyond. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

variable {L : ℝ → ℝ}

theorem core_jet_cont (hl : Continuous L) (hp : ∀ t, 1 ≤ L t) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => iteratedDeriv n (core (L z.1)) z.2) := by
  have he (l x : ℝ) : iteratedDeriv n (core l) x =
      4^n * iteratedDeriv n (cutoff l) (4*x) := by
    unfold core
    rw [iteratedDeriv_comp_const_mul (contDiff_infty.mp (cutoff_smooth l) n) 4]
  simp_rw [he]
  have hc : Continuous (fun z : ℝ × ℝ => (z.1,4*z.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  exact continuous_const.mul ((cutoff_deriv_cont hl hp n).comp hc)

theorem truncated_jet_cont (a : Profile) (hl : Continuous L) (hp : ∀ t, 1 ≤ L t)
    (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => iteratedDeriv n (truncated a (L z.1)) z.2) := by
  let k := fun x => a.k x - 1
  have hk : ContDiff ℝ ∞ k := a.smooth.1.sub contDiff_const
  have he (l x : ℝ) : iteratedDeriv n (truncated a l) x =
      iteratedDeriv n (fun _ => (1:ℝ)) x +
      ∑ i ∈ Finset.range (n+1), n.choose i * iteratedDeriv i (core l) x *
        iteratedDeriv (n-i) k x := by
    have h₁ : ContDiff ℝ n (fun _ : ℝ => (1:ℝ)) := contDiff_const
    have hc := contDiff_infty.mp (core_smooth l) n
    have h₂ := contDiff_infty.mp hk n
    have hm : ContDiff ℝ n (core l * k) := hc.mul h₂
    rw [show truncated a l = (fun _ => (1:ℝ)) + core l * k from rfl,
      iteratedDeriv_add h₁.contDiffAt hm.contDiffAt,
      iteratedDeriv_mul hc.contDiffAt h₂.contDiffAt]
  simp_rw [he,iteratedDeriv_const]
  refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
  have hd := (contDiff_infty.mp hk (n-i)).continuous_iteratedDeriv' (n-i)
  exact (continuous_const.mul (core_jet_cont hl hp i)).mul (hd.comp continuous_snd)

theorem truncated_G_cont (a : Profile) (hl : Continuous L) (hp : ∀ t, 1 ≤ L t) :
    Continuous (fun z : ℝ × ℝ => Quarter.G (truncated a (L z.1)) z.2) := by
  have k := truncated_jet_cont a hl hp 0
  have p := truncated_jet_cont a hl hp 1
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at k p
  let f := fun t x => (deriv (truncated a (L t)) x)^2 + (1 - (truncated a (L t) x)^4)/2
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  exact (k.neg.mul p).add (moving_integral hf)

theorem truncated_B_cont (a : Profile) (hl : Continuous L) (hp : ∀ t, 1 ≤ L t) :
    Continuous (fun z : ℝ × ℝ => Quarter.B (truncated a (L z.1)) z.2) := by
  have k := truncated_jet_cont a hl hp 0
  have p := truncated_jet_cont a hl hp 1
  have q := truncated_jet_cont a hl hp 2
  have r := truncated_jet_cont a hl hp 4
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at k p q r
  have c₂ := ((continuous_const (y := (5/2:ℝ))).mul (k.pow 2)).mul q
  have c₃ := ((continuous_const (y := (3:ℝ))).mul k).mul (p.pow 2)
  have c₅ := (continuous_const (y := (1/2:ℝ))).mul (k.pow 5)
  exact ((((r.neg.sub c₂).sub c₃).sub c₅).add (continuous_const.mul k)).add
    ((truncated_G_cont a hl hp).mul p)

def baseForce (a : Profile) (L : ℝ → ℝ) (t x : ℝ) :=
  Quarter.B (truncated a (L t)) x +
    Quarter.G (truncated a (L t)) (L t) * rate (L t) 1 (4*x) * (a.k x-1)

theorem base_cont (a : Profile) (hl : Continuous L) (hp : ∀ t, 1 ≤ L t) :
    Continuous (Function.uncurry (baseForce a L)) := by
  have he : Continuous (fun z : ℝ × ℝ => (z.1,L z.1)) :=
    continuous_fst.prodMk (hl.comp continuous_fst)
  have hc : Continuous (fun z : ℝ × ℝ => (z.1,4*z.2)) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  exact (truncated_B_cont a hl hp).add
    ((((truncated_G_cont a hl hp).comp he).mul ((rate_cont hl hp 1).comp hc)).mul
      ((a.smooth.1.continuous.comp continuous_snd).sub continuous_const))

theorem base_supported (a : Profile) (hp : ∀ t, 1 ≤ L t) :
    ∀ t x, L t ≤ x → baseForce a L t x = 0 := by
  intro t x hx
  have ht := hp t
  have he : truncated a (L t) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [lt_mem_nhds (show L t / 5 < x by linarith)] with y hy
    rw [truncated, core_zero ht hy.le,zero_mul,add_zero]
  have hj (n : ℕ) : iteratedDeriv (n+1) (truncated a (L t)) x = 0 := by
    rw [he.iteratedDeriv_eq,iteratedDeriv_const,if_neg (Nat.succ_ne_zero n)]
  have h₁ := hj 0
  have h₂ := hj 1
  have h₄ := hj 3
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₁ h₂ h₄
  rw [baseForce,Quarter.B,h₁,h₂,h₄,he.eq_of_nhds,
    rate_out ht 1 (Or.inr (show 3*L t/4 ≤ 4*x by linarith))]
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_jet_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_G_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_B_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.base_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.base_supported
