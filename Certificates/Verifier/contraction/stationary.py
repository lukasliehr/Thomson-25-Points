"""Optional larger boxes using exact stationarity at the unknown tuple."""
import align
import lift
from kernel import central, A

if __name__ == '__main__':
    for label in [1,0]:
        P,T,R,D,inv=central(label)
        align.coefficients(P,A('.013'))
        align.scalars(stationary=True)
        lift.run(label,stationary=True)
        print("Stationary 0.013 box passed for center",label,flush=True)
