-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/CertificateCheck.lean. Licensed under Apache-2.0. -/

public import EMC.CertificateDefs
public import EMC.CertificatePoly
import all Mathlib.Data.Real.Basic

@[expose] public section

namespace EMC.Cert.Check

open Poly

noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

structure Row where
  x : E
  b : E
  j : E
  ℓ : E
  τ : E
  u : E
  C : E

def row1 : Row := ⟨419/1000,37/1000,316/1000,170/1000,3151/1000,828/1000,-135/1000⟩
def row2 : Row := ⟨325/1000,52/1000,335/1000,75/1000,2779/1000,609/1000,-261/1000⟩
def row3 : Row := ⟨276/1000,61/1000,342/1000,31/1000,2476/1000,471/1000,-261/1000⟩
def row4 : Row := ⟨229/1000,68/1000,343/1000,-8/1000,2301/1000,375/1000,-253/1000⟩

def cfrac (ns ds : Coeffs) : E :=
  ⟨fun z => ev ns z / ev ds z, ns, ds, pos ds, by
    intro z hz ok
    exact ⟨ev_pos ok hz,rfl⟩⟩

def ε (k : E) := 4 / ((3*k-1)*(3*k-2))
def a (k : E) := (5*k+1 - 2*(2*k+1)*ε k)/(3*(3*k+1))
def ρ (k : E) := k/(2*k+1)
def d (k : E) := (k-1)/(2*k)
def t (k : E) := d k * (k-2)/(2*k-1)
def v (k : E) := a k * (1-a k)
def c (k : E) := 1 - a k / ρ k
def M (k : E) := 2*k/(3*k+1)*(1+ε k) - 1/6 + 7/4*ε k

def κ (k : E) :=
  short (k*(2*k+1)/((3*k+1)*(3*k)))
    ((2*k+1)/(3*(3*k+1)))
def p₁ (k : E) := k/(3*k+1)
def p₂ (k : E) := p₁ k * (k-1)/(3*k)
def p₃ (k : E) := p₂ k * (k-2)/(3*k-1)
def p₄ (k : E) := p₃ k * (k-3)/(3*k-2)
def H3 (k : E) :=
  short ((p₁ k - 3*p₂ k + 2*p₃ k)/κ k)
    ((k+1)/(3*k-1))
def H4 (k : E) :=
  short ((p₁ k - 7*p₂ k + 12*p₃ k - 6*p₄ k)/κ k)
    (-(3*k*k-3*k-2)/((3*k-2)*(3*k-1)))
def H22 (k : E) :=
  short (3*(p₂ k - 2*p₃ k + p₄ k)/(sq (κ k)))
    (18*k*(k-1)*(3*k+1)/((2*k+1)*(3*k-2)*(3*k-1)))

def mLo (k : E) :=
  short ((2*ρ k*a k - (sq (a k))*(2-ρ k))/(ρ k*(2+a k)))
    (cfrac [139683393192,50415201380,7797669086,669962595,34533036,1067850,18342,135] [2223444636880,786199368084,119132475632,10028202621,506448534,15345000,258282,1863])
def mHi (k : E) :=
  short (a k + (1-3*a k)/(3*ρ k))
    (cfrac [1307248,267502,20547,702,9] [12524520,2526846,191151,6426,81])
def wLo (k m : E) := (m - a k*c k - t k*v k)/(1-t k)
def wHi (k m : E) := (m - a k*c k + d k*v k)/(1+d k)
def wLL (k : E) :=
  short (wLo k (mLo k))
    (cfrac [49373258243486832,24742028995562424,5577729711986084,744903331116834,65263991351860,3919676768898,163426229256,4670801190,87575508,972702,4860] [479072719929639696,241377368879994464,54722389260525944,7351069416487056,647986467539757,39163819443354,1643622261147,47295783036,893042739,9991674,50301])

def wLH (k : E) :=
  short (wHi k (mLo k))
    (cfrac [234096456548418240,118571093264274032,27023330990757456,3649379710959100,323394609673428,19649625015648,829045117368,23983385724,455279076,5121144,25920] [1369172527155234632,693067724253341372,157864669837976682,21307361686192425,1887221836407087,114614254906353,4833603472059,139773802419,2652338925,29824119,150903])

def wHL (k : E) :=
  short (wLo k (mHi k))
    (cfrac [421733688648,147418547992,22076696938,1836049428,91584612,2739960,45522,324] [2698585682184,949901012628,143277486246,12004355871,603370944,18193410,304722,2187])

def wHH (k : E) :=
  short (wHi k (mHi k))
    (cfrac [1535917436080,543642901720,82461210216,6948322776,351259632,10653552,179496,1296] [7712460393828,2732920401312,415008546381,35009611425,1771908858,53804574,907605,6561])

def B1 (k m : E) :=
  (3*k)/((3*k+1)*ρ k)*(ρ k*(2+a k)*m + (sq (a k))*(2-ρ k) - 2*ρ k*a k)
def B2 (k m w : E) :=
  (sq (c k)) + (t k-d k)*(m-a k*c k) + d k*t k*v k + (1-d k*t k-t k+d k)*w


def q (r : Row) (_k : E) := -2*r.x/(1+(sq (r.x)))
def σ (r : Row) (_k : E) := (1-(sq (r.x)))/(1+(sq (r.x)))
def D (r : Row) (k : E) := (sq (r.j))/(2*r.b) - d k
def R (r : Row) (k : E) := (1-q r k)*(r.ℓ+2*r.b*r.τ)+σ r k*r.j
def h (r : Row) (k : E) := (r.C - (1-q r k)*(r.u-r.b*(sq (r.τ))) - q r k*D r k)/σ r k
def P3 (r : Row) (k : E) := 18*r.b*(1+d k+3*r.ℓ)*H3 k
def P4 (r : Row) (k : E) := 81*(sq (r.b))*H4 k

def F (r : Row) (k m w : E) :=
  B2 k m w + 2*r.u*c k + (sq (r.u)) + a k*((sq (D r k))+(sq (h r k))-2*D r k*r.u)
    - 2*r.C*m - 6*R r k*d k*w + 9*(sq (r.ℓ))*w + 6*(1-D r k)*r.ℓ*w + 6*r.j*h r k*w
    + 18*r.b*(c k+d k*a k+r.u)*w + 81*(sq (r.b))*H22 k*(sq w) + (P3 r k*M k+P4 r k*(sq (M k)))*w


def verify (r : Row) (k : E) :=
  lt (H4 k) (0) &&
  lt (0) (H22 k) &&
  lt (0) (r.b) &&
  lt (q r k) (1) &&
  lt (0) (σ r k) &&
  lt (0) (R r k) &&
  lt (0) (P3 r k + 2*P4 r k*M k) &&
  lt (25*B1 k (mLo k)) (17*wLL k) &&
  lt (25*B1 k (mHi k)) (17*wHL k) &&
  lt (F r k (mLo k) (wLL k)) (0) &&
  lt (F r k (mLo k) (wLH k)) (0) &&
  lt (F r k (mHi k) (wHL k)) (0) &&
  lt (F r k (mHi k) (wHH k)) (0)

structure Matches (r : Row) (z k : ℝ) : Prop where
  x : Cert.x k = r.x.val z
  b : Cert.b k = r.b.val z
  j : Cert.j k = r.j.val z
  ℓ : Cert.ℓ k = r.ℓ.val z
  τ : Cert.τ k = r.τ.val z
  u : Cert.u k = r.u.val z
  C : Cert.C k = r.C.val z

theorem verify_sound {r : Row} {k : E} {z : ℝ} (hz : 0 ≤ z)
    (hr : Matches r z (k.val z)) (hv : verify r k) : Signs (k.val z) := by
  simp only [verify, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,ha⟩,hb⟩,hc⟩,hd⟩ := hv
  constructor
  · exact lt_sound h₁ hz
  · exact lt_sound h₂ hz
  · rw [hr.b]; exact lt_sound h₃ hz
  · rw [Cert.q, hr.x]; exact lt_sound h₄ hz
  · rw [Cert.σ, hr.x]; exact lt_sound h₅ hz
  · rw [Cert.R, Cert.q, Cert.σ, hr.x, hr.ℓ, hr.b, hr.τ, hr.j]
    exact lt_sound h₆ hz
  · rw [Cert.P3, Cert.P4, hr.ℓ, hr.b]
    exact lt_sound h₇ hz
  · exact lt_sound h₈ hz
  · exact lt_sound h₉ hz
  all_goals
    simp only [Cert.F, Cert.D, Cert.h, Cert.R, Cert.P3, Cert.P4, Cert.q, Cert.σ,
      hr.x, hr.b, hr.j, hr.ℓ, hr.τ, hr.u, hr.C]
  · exact lt_sound ha hz
  · exact lt_sound hb hz
  · exact lt_sound hc hz
  · exact lt_sound hd hz

end
end EMC.Cert.Check
