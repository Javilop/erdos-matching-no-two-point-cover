-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/CertificateDefs.lean. Licensed under Apache-2.0. -/

public import Mathlib.Data.Real.Basic

@[expose] public section

/-! Scalar quantities used in the square test.
The argument k is real so that the sign checks may be proved on whole intervals. -/

namespace EMC.Cert

noncomputable section

def ε (k : ℝ) := 4 / ((3*k-1)*(3*k-2))
def a (k : ℝ) := (5*k+1 - 2*(2*k+1)*ε k)/(3*(3*k+1))
def ρ (k : ℝ) := k/(2*k+1)
def d (k : ℝ) := (k-1)/(2*k)
def t (k : ℝ) := d k * (k-2)/(2*k-1)
def v (k : ℝ) := a k * (1-a k)
def c (k : ℝ) := 1 - a k / ρ k
def M (k : ℝ) := 2*k/(3*k+1)*(1+ε k) - 1/6 + 7/4*ε k

def κ (k : ℝ) := k*(2*k+1)/((3*k+1)*(3*k))
def p₁ (k : ℝ) := k/(3*k+1)
def p₂ (k : ℝ) := p₁ k * (k-1)/(3*k)
def p₃ (k : ℝ) := p₂ k * (k-2)/(3*k-1)
def p₄ (k : ℝ) := p₃ k * (k-3)/(3*k-2)
def H3 (k : ℝ) := (p₁ k - 3*p₂ k + 2*p₃ k)/κ k
def H4 (k : ℝ) := (p₁ k - 7*p₂ k + 12*p₃ k - 6*p₄ k)/κ k
def H22 (k : ℝ) := 3*(p₂ k - 2*p₃ k + p₄ k)/(κ k)^2

def mLo (k : ℝ) := (2*ρ k*a k - (a k)^2*(2-ρ k))/(ρ k*(2+a k))
def mHi (k : ℝ) := a k + (1-3*a k)/(3*ρ k)
def wLo (k m : ℝ) := (m - a k*c k - t k*v k)/(1-t k)
def wHi (k m : ℝ) := (m - a k*c k + d k*v k)/(1+d k)
def B1 (k m : ℝ) :=
  (3*k)/((3*k+1)*ρ k)*(ρ k*(2+a k)*m + (a k)^2*(2-ρ k) - 2*ρ k*a k)
def B2 (k m w : ℝ) :=
  (c k)^2 + (t k-d k)*(m-a k*c k) + d k*t k*v k + (1-d k*t k-t k+d k)*w

def entry (k x₁ x₂ x₃ x₄ : ℝ) :=
  (if k < 4 then x₁ else if k < 8 then x₂ else if k < 20 then x₃ else x₄)/1000

def x (k : ℝ) := entry k 419 325 276 229
def b (k : ℝ) := entry k 37 52 61 68
def j (k : ℝ) := entry k 316 335 342 343
def ℓ (k : ℝ) := entry k 170 75 31 (-8)
def τ (k : ℝ) := entry k 3151 2779 2476 2301
def u (k : ℝ) := entry k 828 609 471 375
def C (k : ℝ) := entry k (-135) (-261) (-261) (-253)

def q (k : ℝ) := -2*x k/(1+(x k)^2)
def σ (k : ℝ) := (1-(x k)^2)/(1+(x k)^2)
def D (k : ℝ) := (j k)^2/(2*b k) - d k
def R (k : ℝ) := (1-q k)*(ℓ k+2*b k*τ k)+σ k*j k
def h (k : ℝ) := (C k - (1-q k)*(u k-b k*(τ k)^2) - q k*D k)/σ k
def P3 (k : ℝ) := 18*b k*(1+d k+3*ℓ k)*H3 k
def P4 (k : ℝ) := 81*(b k)^2*H4 k

def F (k m w : ℝ) :=
  B2 k m w + 2*u k*c k + (u k)^2 + a k*((D k)^2+(h k)^2-2*D k*u k)
    - 2*C k*m - 6*R k*d k*w + 9*(ℓ k)^2*w + 6*(1-D k)*ℓ k*w + 6*j k*h k*w
    + 18*b k*(c k+d k*a k+u k)*w + 81*(b k)^2*H22 k*w^2 + (P3 k*M k+P4 k*(M k)^2)*w

structure Signs (k : ℝ) : Prop where
  H4_neg : H4 k < 0
  H22_pos : 0 < H22 k
  b_pos : 0 < b k
  q_lt : q k < 1
  σ_pos : 0 < σ k
  R_pos : 0 < R k
  slope : 0 < P3 k + 2*P4 k*M k
  weightLo : 25*B1 k (mLo k) < 17*wLo k (mLo k)
  weightHi : 25*B1 k (mHi k) < 17*wLo k (mHi k)
  cornerLL : F k (mLo k) (wLo k (mLo k)) < 0
  cornerLH : F k (mLo k) (wHi k (mLo k)) < 0
  cornerHL : F k (mHi k) (wLo k (mHi k)) < 0
  cornerHH : F k (mHi k) (wHi k (mHi k)) < 0

end

end EMC.Cert
