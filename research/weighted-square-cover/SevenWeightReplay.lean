import Mathlib.Tactic

namespace SevenWeights

def scale : Int := 2000 * 2^19

structure Sample where
  x : Int
  y : Int
  weight : Int

structure Box where
  x : Int
  y : Int
  angle : Int
  depth : Nat

def cellOrbit (i : Int) : List Sample :=
  let weight := if i < 3 then 10 else 5
  [450+50*i, 1550-50*i].flatMap fun e =>
    [875+i, 1125-i].flatMap fun f => [⟨e,f,weight⟩, ⟨f,e,weight⟩]

def samples : List Sample :=
  let cell := ⟨1000,1000,32⟩ :: ([0,1,2,3,4,5].flatMap cellOrbit)
  cell.flatMap fun p =>
    [-1,0,1].flatMap fun i =>
      [-1,0,1].map fun j => ⟨p.x*(scale/2000)+i*scale, p.y*(scale/2000)+j*scale, p.weight⟩

def ceilRatio (numerator denominator : Int) : Int :=
  -((-numerator) / denominator)

def centerWidth (box : Box) : Int :=
  (scale / 4) / 2^box.depth

def angleWidth (box : Box) : Int :=
  (21 * scale / 100) / 2^box.depth

def children (box : Box) : List Box :=
  let halfCenter := centerWidth box / 2
  let halfAngle := angleWidth box / 2
  [box.x-halfCenter, box.x+halfCenter].flatMap fun x =>
    [box.y-halfCenter, box.y+halfCenter].flatMap fun y =>
      [box.angle-halfAngle, box.angle+halfAngle].map fun a => ⟨x,y,a,box.depth+1⟩

def retained (box : Box) (points : List Sample) : List Sample :=
  let u := box.angle
  let c := scale*scale-u*u
  let t := 2*scale*u
  let bound := (scale*scale+u*u) *
    (scale/2 + ceilRatio (3 * centerWidth box) 2 + 2 * angleWidth box)
  points.filter fun p =>
    let x := p.x-box.x
    let y := p.y-box.y
    decide (|c*x+t*y| ≤ bound ∧ |t*x-c*y| ≤ bound)

def exceedsAngle (box : Box) : Bool :=
  decide ((scale + box.angle - angleWidth box)^2 > 2*scale^2)

def familyUpper (box : Box) (center : Int) : Int :=
  let u := box.angle
  let b := angleWidth box
  let a := centerWidth box
  let low := u-b
  let high := u+b
  let c := scale*(scale^2-high^2) / (scale^2+high^2)
  let t := 2*scale^2*low / (scale^2+low^2)
  let w := if (scale+high)^2 ≤ 2*scale^2 then
      scale*(scale^2-high^2+2*scale*high) / (scale^2+high^2)+1
    else scale*1414214/1000000+1
  let cap := ceilRatio (10000*scale) c
  if t = 0 then cap
  else
    let two := ceilRatio (20000*scale) (scale+c+t)
    let single := ceilRatio (5000*(w-2*(center-a))*scale) (c*t)
    max two (min cap single)

def totalUpper (box : Box) (points : List Sample) : Int :=
  let weight := points.foldl (fun mass p => mass+p.weight) 0
  familyUpper box box.x + familyUpper box box.y + 25*weight

def canBisect (box : Box) : Bool :=
  decide (box.depth < 16 ∧ centerWidth box % 2 = 0 ∧ angleWidth box % 2 = 0)

def replay : Nat → Box → List Sample → Bool
  | 0, _, _ => false
  | fuel+1, box, points =>
    if exceedsAngle box then true
    else
      let candidates := retained box points
      if totalUpper box candidates ≤ 33600 then true
      else canBisect box && (children box).all (fun child => replay fuel child candidates)

def root : Box := ⟨scale/4,scale/4,21*scale/100,0⟩

example : samples.length = 441 := by decide +kernel

example : (cellOrbit 0).length = 8 := by decide

#eval replay 17 root samples

end SevenWeights
