import Threshold.RateChoose

/-! Rational chart coordinates and simultaneous nonsingularity. -/

namespace RateCut
open Finset Function
open scoped Classical
noncomputable section

namespace Frames3
open Matrix Polynomial Filter

variable {K I J L N : Type} [Field K]

variable [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

/-- A directed request viewed in its own coordinates. Columns P and
Q contain its possible interferers. Column B carries the demand. -/
structure Chart (N I K : Type) [Field K] [Fintype N] [Fintype I] [DecidableEq I] where
  p : Matrix N I K
  q : Matrix N I K
  b : Matrix N I K
  l : Matrix I N K
  m : Matrix I N K
  d : Matrix I N K
  lp : l*p = 1
  lq : l*q = 0
  lb : l*b = 0
  mp : m*p = 0
  mq : m*q = 1
  mb : m*b = 0
  dp : d*p = 0
  dq : d*q = 0
  db : d*b = 1

namespace Chart
variable (S : Chart N I K) (H : Matrix N N K)

def l' := S.pᵀ * H
def m' := S.qᵀ * H
def d' := S.bᵀ * H

def rm (Z : Matrix N I K) :=
  Z - S.q * ((S.m' H * S.q)⁻¹ * (S.m' H * Z))

def part := S.rm H S.p
def top := S.rm H S.b
def aux := (S.l' H * S.part H)⁻¹ * (S.l' H * S.top H)
def D := S.top H - S.part H * S.aux H
def A := S.b - S.D H
def C := S.q - S.p * ((S.d' H * S.p)⁻¹ * (S.d' H * S.q))
def gram := S.d' H * S.A H
def last := S.d' H * S.D H

structure Ready : Prop where
  qr : IsUnit (S.m' H * S.q).det
  pr : IsUnit (S.l' H * S.part H).det
  bp : IsUnit (S.d' H * S.p).det
  bg : IsUnit (S.d' H * S.b).det
  ba : IsUnit (S.gram H).det
  bd : IsUnit (S.last H).det

omit [DecidableEq N] in
theorem flexible : Flexible S.Ready := by
  intro M N' s h
  let g (t : K) := M + t • N'
  have h0 : Safe s g := Safe.line _ _
  have hl : Safe s (fun t => S.l' (g t)) := (Safe.const _).mul h0
  have hm : Safe s (fun t => S.m' (g t)) := (Safe.const _).mul h0
  have hx : Safe s (fun t => S.d' (g t)) := (Safe.const _).mul h0
  have hq := hm.mul (Safe.const S.q)
  have hqi := hq.inv h.qr
  have hy (Z) : Safe s (fun t => S.rm (g t) Z) :=
    (Safe.const Z).sub ((Safe.const _).mul (hqi.mul (hm.mul (Safe.const _))))
  have hp := hl.mul (hy S.p)
  have ht := (hp.inv h.pr).mul (hl.mul (hy S.b))
  have hd : Safe s (fun t => S.D (g t)) :=
    (hy _).sub ((hy _).mul ht)
  have ha : Safe s (fun t => S.A (g t)) := (Safe.const _).sub hd
  filter_upwards [hq.generic h.qr,hp.generic h.pr,(hx.mul (Safe.const S.p)).generic h.bp,
    (hx.mul (Safe.const S.b)).generic h.bg,(hx.mul ha).generic h.ba,(hx.mul hd).generic h.bd]
    with t ht1 ht2 ht3 ht4 ht5 ht6
  exact ⟨ht1,ht2,ht3,ht4,ht5,ht6⟩

end Chart
end Frames3

end
end RateCut
