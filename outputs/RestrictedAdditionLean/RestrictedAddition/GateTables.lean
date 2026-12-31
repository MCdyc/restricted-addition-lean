import RestrictedAddition.GateLayer

namespace RA.Gate
open Tour (Mask Out)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem check_00000 : ∀ p q r u v w : Bool,
    enough ⟨false,false,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_00001 : ∀ p q r u v w : Bool,
    enough ⟨false,false,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_00010 : ∀ p q r u v w : Bool,
    enough ⟨false,false,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_00011 : ∀ p q r u v w : Bool,
    enough ⟨false,false,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_00100 : ∀ p q r u v w : Bool,
    enough ⟨false,false,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_00101 : ∀ p q r u v w : Bool,
    enough ⟨false,false,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_00110 : ∀ p q r u v w : Bool,
    enough ⟨false,false,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_00111 : ∀ p q r u v w : Bool,
    enough ⟨false,false,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01000 : ∀ p q r u v w : Bool,
    enough ⟨false,true,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01001 : ∀ p q r u v w : Bool,
    enough ⟨false,true,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01010 : ∀ p q r u v w : Bool,
    enough ⟨false,true,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01011 : ∀ p q r u v w : Bool,
    enough ⟨false,true,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01100 : ∀ p q r u v w : Bool,
    enough ⟨false,true,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01101 : ∀ p q r u v w : Bool,
    enough ⟨false,true,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01110 : ∀ p q r u v w : Bool,
    enough ⟨false,true,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_01111 : ∀ p q r u v w : Bool,
    enough ⟨false,true,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10000 : ∀ p q r u v w : Bool,
    enough ⟨true,false,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10001 : ∀ p q r u v w : Bool,
    enough ⟨true,false,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10010 : ∀ p q r u v w : Bool,
    enough ⟨true,false,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10011 : ∀ p q r u v w : Bool,
    enough ⟨true,false,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10100 : ∀ p q r u v w : Bool,
    enough ⟨true,false,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10101 : ∀ p q r u v w : Bool,
    enough ⟨true,false,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10110 : ∀ p q r u v w : Bool,
    enough ⟨true,false,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_10111 : ∀ p q r u v w : Bool,
    enough ⟨true,false,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11000 : ∀ p q r u v w : Bool,
    enough ⟨true,true,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11001 : ∀ p q r u v w : Bool,
    enough ⟨true,true,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11010 : ∀ p q r u v w : Bool,
    enough ⟨true,true,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11011 : ∀ p q r u v w : Bool,
    enough ⟨true,true,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11100 : ∀ p q r u v w : Bool,
    enough ⟨true,true,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11101 : ∀ p q r u v w : Bool,
    enough ⟨true,true,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11110 : ∀ p q r u v w : Bool,
    enough ⟨true,true,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_11111 : ∀ p q r u v w : Bool,
    enough ⟨true,true,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem table (m : Mode) (s : Mask) : enough m s ∧ ∀ x y z : Bool, safe m s ⟨x,y,z⟩ := by
  obtain ⟨a,b,c,d,e⟩ := m
  obtain ⟨p,q,r,u,v,w⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact check_00000 p q r u v w
  · exact check_00001 p q r u v w
  · exact check_00010 p q r u v w
  · exact check_00011 p q r u v w
  · exact check_00100 p q r u v w
  · exact check_00101 p q r u v w
  · exact check_00110 p q r u v w
  · exact check_00111 p q r u v w
  · exact check_01000 p q r u v w
  · exact check_01001 p q r u v w
  · exact check_01010 p q r u v w
  · exact check_01011 p q r u v w
  · exact check_01100 p q r u v w
  · exact check_01101 p q r u v w
  · exact check_01110 p q r u v w
  · exact check_01111 p q r u v w
  · exact check_10000 p q r u v w
  · exact check_10001 p q r u v w
  · exact check_10010 p q r u v w
  · exact check_10011 p q r u v w
  · exact check_10100 p q r u v w
  · exact check_10101 p q r u v w
  · exact check_10110 p q r u v w
  · exact check_10111 p q r u v w
  · exact check_11000 p q r u v w
  · exact check_11001 p q r u v w
  · exact check_11010 p q r u v w
  · exact check_11011 p q r u v w
  · exact check_11100 p q r u v w
  · exact check_11101 p q r u v w
  · exact check_11110 p q r u v w
  · exact check_11111 p q r u v w

theorem all_safe (m : Mode) (s : Mask) (k : Out) : safe m s k := (table m s).2 k.x k.y k.z

theorem all_enough (m : Mode) (s : Mask) : enough m s := (table m s).1

end RA.Gate
