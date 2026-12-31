import RestrictedAddition.TourCheck

namespace RA.Tour

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem check_0000 : ∀ p q r u v w : Bool,
    enough ⟨false,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_0001 : ∀ p q r u v w : Bool,
    enough ⟨false,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_0010 : ∀ p q r u v w : Bool,
    enough ⟨false,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_0011 : ∀ p q r u v w : Bool,
    enough ⟨false,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_0100 : ∀ p q r u v w : Bool,
    enough ⟨false,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_0101 : ∀ p q r u v w : Bool,
    enough ⟨false,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_0110 : ∀ p q r u v w : Bool,
    enough ⟨false,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_0111 : ∀ p q r u v w : Bool,
    enough ⟨false,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨false,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1000 : ∀ p q r u v w : Bool,
    enough ⟨true,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1001 : ∀ p q r u v w : Bool,
    enough ⟨true,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1010 : ∀ p q r u v w : Bool,
    enough ⟨true,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1011 : ∀ p q r u v w : Bool,
    enough ⟨true,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,false,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1100 : ∀ p q r u v w : Bool,
    enough ⟨true,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,false,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1101 : ∀ p q r u v w : Bool,
    enough ⟨true,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,false,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1110 : ∀ p q r u v w : Bool,
    enough ⟨true,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,true,false⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem check_1111 : ∀ p q r u v w : Bool,
    enough ⟨true,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ∧
    ∀ x y z : Bool, safe ⟨true,true,true,true⟩ ⟨p,q,r,u,v,w⟩ ⟨x,y,z⟩ := by decide +kernel

private theorem table (m : Mode) (s : Mask) : enough m s ∧ ∀ x y z : Bool, safe m s ⟨x,y,z⟩ := by
  obtain ⟨a,b,c,d⟩ := m
  obtain ⟨p,q,r,u,v,w⟩ := s
  cases a <;> cases b <;> cases c <;> cases d
  · exact check_0000 p q r u v w
  · exact check_0001 p q r u v w
  · exact check_0010 p q r u v w
  · exact check_0011 p q r u v w
  · exact check_0100 p q r u v w
  · exact check_0101 p q r u v w
  · exact check_0110 p q r u v w
  · exact check_0111 p q r u v w
  · exact check_1000 p q r u v w
  · exact check_1001 p q r u v w
  · exact check_1010 p q r u v w
  · exact check_1011 p q r u v w
  · exact check_1100 p q r u v w
  · exact check_1101 p q r u v w
  · exact check_1110 p q r u v w
  · exact check_1111 p q r u v w

theorem all_safe (m : Mode) (s : Mask) (k : Out) : safe m s k := (table m s).2 k.x k.y k.z

theorem all_enough (m : Mode) (s : Mask) : enough m s := (table m s).1

end RA.Tour
