import LengthGrowth.ActualFlow.PassCut
import LengthGrowth.ActualFlow.ReadMain
import LengthGrowth.ActualFlow.ScaleJoint

/-! The cut profile in fractional coordinates. We use the right-hand
speed at zero to extend its time derivative continuously to all times. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
variable (S : ReadFamily a R D η K M N J ρ F T) {g : Forcing}

theorem quarter_cont (hg : readBall a R D η K M N J ρ g) :
    Continuous (actualQuarter a R (S.offset g)) :=
  (length_cont R a.w).add (S.law hg).cont

theorem quarter_one (hg : readBall a R D η K M N J ρ g) (t : ℝ) :
    1 ≤ actualQuarter a R (S.offset g) t :=
  ((S.law hg).actual S.domain.ready (S.data hg)).2.1 t

def background (g : Forcing) (t z : ℝ) : ℝ :=
  let l := actualQuarter a R (S.offset g) t
  truncated a l (l*z)

def bgRate (g : Forcing) (t z : ℝ) : ℝ :=
  let l := actualQuarter a R (S.offset g) t
  let s := max t 0
  (-driftEnd a (lengthAt R a.w s) (S.offset g s) (S.u g s)) *
    (rate l 1 (4*(l*z)) * (a.k (l*z)-1) + z * deriv (truncated a l) (l*z))

theorem background_cont (hg : readBall a R D η K M N J ρ g) :
    Continuous (Function.uncurry (S.background g)) := by
  have hl := S.quarter_cont hg
  have hk := truncated_jet_cont a hl (S.quarter_one hg) 0
  simp only [iteratedDeriv_zero] at hk
  exact hk.comp (continuous_fst.prodMk ((hl.comp continuous_fst).mul continuous_snd))

theorem bgRate_cont (hg : readBall a R D η K M N J ρ g) :
    Continuous (Function.uncurry (S.bgRate g)) := by
  let l := actualQuarter a R (S.offset g)
  have hl : Continuous l := S.quarter_cont hg
  have hs : Continuous (fun t : ℝ => max t 0) := continuous_id'.max continuous_const
  have hc : Continuous (fun t : ℝ => -driftEnd a (lengthAt R a.w (max t 0))
      (S.offset g (max t 0)) (S.u g (max t 0))) := by
    have h := ((S.rate_cont hg).comp_continuous hs (fun t => le_max_right t 0)).add
      (continuous_const (y := a.w))
    change Continuous (fun t : ℝ => S.speed g (max t 0) + a.w) at h
    simpa only [speed,selectedRate,lengthVelocity,lengthRate,offset,
      sub_add_cancel] using h
  have hx : Continuous (fun p : ℝ × ℝ => l p.1*p.2) :=
    (hl.comp continuous_fst).mul continuous_snd
  have hp := truncated_jet_cont a hl (S.quarter_one hg) 1
  simp only [iteratedDeriv_one] at hp
  have hr := Join.rate_cont hl (S.quarter_one hg) 1
  exact (hc.comp continuous_fst).mul
    (((hr.comp (continuous_fst.prodMk ((continuous_const (y := (4:ℝ))).mul hx))).mul
      ((a.smooth.1.continuous.comp hx).sub (continuous_const (y := (1:ℝ))))).add
        (continuous_snd.mul (hp.comp (continuous_fst.prodMk hx))))

theorem bgRate_eq (_hg : readBall a R D η K M N J ρ g) (t : ℝ) (ht : 0 ≤ t) (z : ℝ) :
    S.bgRate g t z =
      let l := actualQuarter a R (S.offset g) t
      (-driftEnd a (lengthAt R a.w t) (S.offset g t) (S.u g t)) *
        (rate l 1 (4*(l*z)) * (a.k (l*z)-1) + z * deriv (truncated a l) (l*z)) := by
  simp only [bgRate,max_eq_left ht]

theorem background_deriv (hg : readBall a R D η K M N J ρ g) (t : ℝ)
    (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun τ => S.background g τ z) (S.bgRate g t z) t := by
  rw [S.bgRate_eq hg t ht.le z]
  exact pass_cut a (zero_lt_one.trans_le (S.quarter_one hg t)) (S.quarter_derivative hg ht) z

#print axioms quarter_cont
#print axioms quarter_one
#print axioms background_cont
#print axioms bgRate_cont
#print axioms bgRate_eq
#print axioms background_deriv

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily
