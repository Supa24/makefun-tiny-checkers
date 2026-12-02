import json,os,urllib.request as U
M=0xFFFFFFFF
ER,OR,FA,FH=0x0F0F0F0F,0xF0F0F0F0,0x01010101,0x80808080
def UL(x):return((x&ER&~FA)<<3|(x&OR)<<4)&M
def UR(x):return((x&ER)<<4|(x&OR&~FH)<<5)&M
def DL(x):return((x&ER&~FA)>>5|(x&OR)>>4)&M
def DR(x):return((x&ER)>>4|(x&OR&~FH)>>3)&M
AD=(UL,UR,DL,DR)
MIR=list(range(31,-1,-1));VM=[];VK=[]
for i in range(32):
 r,f=i//4,2*(i%4)+(i//4&1)
 VM.append(100+(0,4,8,13,20,30,44,0)[r]+(-2,1,3,3,3,3,1,-2)[f])
 VK.append(314-abs(2*r-7)-abs(2*f-7))
def ev(a,b,c,d):
 mt=100*(a.bit_count()-c.bit_count())+300*(b.bit_count()-d.bit_count())
 s=mt
 for x,t,mr,g in((a,VM,0,1),(b,VK,0,1),(c,VM,1,-1),(d,VK,1,-1)):
  while x:
   l=x&-x;i=l.bit_length()-1;s+=g*t[MIR[i]if mr else i];x^=l
 t=(a|b|c|d).bit_count()
 return s+mt*(12-t)//24 if t<12 else s
def jmp(p,k,mm,mk,fm,fk,dm,la,pa,cv,out):
 for D in(AD if k else dm):
  mid=D(p)
  if mid&(fm|fk):
   la2=D(mid)
   if la2 and not la2&(mm|mk|fm|fk):
    if mid&fm:nfm,nfk,v=fm&~mid,fk,cv+100
    else:nfm,nfk,v=fm,fk&~mid,cv+300
    np=pa+[la2.bit_length()-1]
    if not k and la2&la:out.append((nfm,nfk,la2,1,np,v))
    else:
     n=len(out)
     jmp(la2,k,mm,mk,nfm,nfk,dm,la,np,v,out)
     if len(out)==n:out.append((nfm,nfk,la2,0,np,v))
def gen(a,b,c,d,sd):
 if sd>0:mm,mk,fm,fk,dm=a,b,c,d,(UL,UR)
 else:mm,mk,fm,fk,dm=c,d,a,b,(DL,DR)
 la=0xF0000000 if sd>0 else 15
 mv=[];qv=[]
 for bd,k in((mm,0),(mk,1)):
  x=bd
  while x:
   bit=x&-x;x^=bit
   s=bit.bit_length()-1
   nmm,nmk=(mm,mk&~bit)if k else(mm&~bit,mk)
   out=[]
   jmp(bit,k,nmm,nmk,fm,fk,dm,la,[s],0,out)
   for nfm,nfk,ld,cr,pa,v in out:
    fmm,fmk=(nmm,nmk|ld)if k or cr else(nmm|ld,nmk)
    mv.append((fmm,fmk,nfm,nfk,v,pa))
   if not out:
    for D in(AD if k else dm):
     t=D(bit)
     if t and not t&(mm|mk|fm|fk):
      cr=not k and bool(t&la)
      fmm,fmk=(mm,mk&~bit|t)if k else(mm&~bit,mk|t)if cr else(mm&~bit|t,mk)
      qv.append((fmm,fmk,fm,fk,0,[s,t.bit_length()-1]))
 mv=mv or qv
 return mv if sd>0 else[(m[2],m[3],m[0],m[1],m[4],m[5])for m in mv]
class AB(Exception):pass
TT={};ND=[0];CP=[9000];MT=100000
def S(a,b,c,d,sd,dp,al,be,nc,pl):
 ND[0]+=1
 if ND[0]>CP[0]:raise AB
 if nc>=40:return 0
 key=(a,b,c,d,sd,nc if nc>15 else 0)
 e=TT.get(key);ttm=None
 if e:
  ed,evl,fl,bm=e
  if ed>=dp:
   if fl==0:return evl
   if fl==1:al=max(al,evl)
   else:be=min(be,evl)
   if al>=be:return evl
  ttm=bm
 mv=gen(a,b,c,d,sd)
 if not mv:return-MT+pl
 if dp<=0 and mv[0][4]==0:return ev(a,b,c,d)*sd
 mv.sort(key=lambda m:(m[:4]!=ttm,-m[4]))
 bst=-10*MT;bm=None;a0=al
 for na,nb,n2,nd,v,pa in mv:
  val=-S(na,nb,n2,nd,-sd,dp-1 if dp>0 else 0,-be,-al,0 if v else nc+1,pl+1)
  if val>bst:bst,bm=val,(na,nb,n2,nd)
  if bst>al:al=bst
  if al>=be:break
 TT[key]=(dp,bst,0 if a0<bst<be else 2 if bst<=a0 else 1,bm)
 return bst
def nm(i):return"abcdefgh"[2*(i%4)+(i//4&1)]+str(i//4+1)
def ms(m):return"".join(nm(i)for i in m[5])
def choose(a,b,c,d,sd,nc,pl):
 mv=gen(a,b,c,d,sd)
 if len(mv)==1:return ms(mv[0])
 t=(a|b|c|d).bit_count()
 CP[0]=(13000,11000,9000,7000)[(t>=9)+(t>=14)+(t>=20)]
 if pl>80 and t<9 or nc>9 and t<11:CP[0]=min(CP[0],5000)
 if pl>150 or nc>19 and t<11:CP[0]=min(CP[0],2500)
 ND[0]=0
 bst=mv[0];dp=1
 while dp<=40:
  try:
   sc=[];al=-10*MT
   for m in mv:
    v=-S(m[0],m[1],m[2],m[3],-sd,dp-1,-10*MT,-al,0 if m[4]else nc+1,1)
    sc.append((v,m))
    if v>al:al=v
   sc.sort(key=lambda z:-z[0])
   mv=[m for v,m in sc];bst=mv[0]
  except AB:break
  dp+=1
 return ms(bst)
def parse(p):
 o=[0,0,0,0]
 for i,ch in enumerate(p):
  j="bBwW".find(ch)
  if j>=0:o[j]|=1<<i
 return tuple(o)
def run():
 E=os.environ["MAKEFUN_ENV_URL"]
 def post(p,b):
  return json.load(U.urlopen(U.Request(E+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"})))
 while True:
  g=post("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":
   f=g["position"].split()
   a,b,c,d=parse(f[0])
   v=choose(a,b,c,d,1 if f[1]=="b"else-1,int(f[2]),len(g["moves"]))
   if v not in g["legal_moves"]:v=g["legal_moves"][0]
   g=post("/move",{"game":g["game"],"move":v})
if __name__=="__main__":run()
