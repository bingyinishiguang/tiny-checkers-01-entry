import json,os,urllib.request as R
NB=[];JP=[];SQ=[];MB=[];MW=[];KB=[];KW=[]
FC=(0,1,2,3,3,2,1,0);ADV=(3,0,2,5,9,14,20,0)
S=lambda r,f:r*4+(f-r%2)//2
for i in range(32):
 r=i//4;f=(i%4)*2+r%2;SQ.append(chr(97+f)+str(r+1));a=[[],[],[]];b=[[],[],[]]
 MB.append(100+ADV[r]+FC[f]);MW.append(-100-ADV[7-r]-FC[f]);k=300+FC[f]+FC[r];KB.append(k);KW.append(-k)
 for dr in(-1,1):
  for df in(-1,1):
   u,v=r+dr,f+df
   if 0<=u<8 and 0<=v<8:
    j=S(u,v);a[2].append((1<<j,j));a[0 if dr>0 else 1].append((1<<j,j))
    u2,v2=r+2*dr,f+2*df
    if 0<=u2<8 and 0<=v2<8:
     l=S(u2,v2);b[2].append((1<<j,1<<l,l));b[0 if dr>0 else 1].append((1<<j,1<<l,l))
 NB.append(a);JP.append(b)
def chunk(T):return[[sum(T[sh+j]for j in range(8)if v>>j&1)for v in range(256)]for sh in(0,8,16,24)]
MB,MW,KB,KW=map(chunk,(MB,MW,KB,KW))
def ev(bd):
 s=0
 for T,x in((MB,bd[0]),(KB,bd[1]),(MW,bd[2]),(KW,bd[3])):
  s+=sum(T[c][x>>(8*c)&255]for c in range(4))
 return s
def gen(bd,s):
 bm,bk,wm,wk=bd
 om,ok,em,ek=(bm,bk,wm,wk)if s==0 else(wm,wk,bm,bk)
 far=7-7*s;res=[]
 def conv(m,k,a,b):return(m,k,a,b)if s==0 else(a,b,m,k)
 def dfs(m,k,a,b,cb,path,jl,king,sc):
  went=0
  for mb,lb,land in jl:
   if(a|b)&mb and not(m|k|a|b)&lb:
    went=1;na,nb=a&~mb,b&~mb;nm,nk=m,k
    if king:nk=(k&~cb)|lb
    else:nm=(m&~cb)|lb
    v=sc+(3 if b&mb else 1)
    if not king and land//4==far:res.append((conv(nm&~lb,nk|lb,na,nb),path+SQ[land],1,v+2))
    else:dfs(nm,nk,na,nb,lb,path+SQ[land],JP[land][2 if king else s],king,v)
  if not went and sc:res.append((conv(m,k,a,b),path,1,sc))
 for pieces,king in((om,0),(ok,1)):
  x=pieces;sel=2 if king else s
  while x:l=x&-x;i=l.bit_length()-1;x^=l;dfs(om,ok,em,ek,l,SQ[i],JP[i][sel],king,0)
 if res:return res
 occ=bm|bk|wm|wk;x=om
 while x:
  l=x&-x;i=l.bit_length()-1;x^=l
  for jb,j in NB[i][s]:
   if occ&jb:continue
   nm=(om&~l)|jb;nk=ok;sc=0
   if j//4==far:nm&=~jb;nk|=jb;sc=2
   res.append((conv(nm,nk,em,ek),SQ[i]+SQ[j],0,sc))
 x=ok
 while x:
  l=x&-x;i=l.bit_length()-1;x^=l
  for jb,j in NB[i][2]:
   if not occ&jb:res.append((conv(om,(ok&~l)|jb,em,ek),SQ[i]+SQ[j],0,0))
 return res
TT={};N=[0];INF=10**9;LIM=[INF]
def search(bd,s,nc,d,a,b,p):
 N[0]+=1
 if nc>=40:return 0
 if N[0]>LIM[0]:return ev(bd)if s==0 else-ev(bd)
 ms=gen(bd,s)
 if not ms:return-100000+p
 if d<=0 and not ms[0][2]:return ev(bd)if s==0 else-ev(bd)
 ent=TT.get((bd,s));ttp=ent and ent[3]
 if ent and ent[0]>=d:
  if ent[2]==0:return ent[1]
  if ent[2]==1:a=max(a,ent[1])
  else:b=min(b,ent[1])
  if a>=b:return ent[1]
 ms.sort(key=lambda m:(m[1]!=ttp,-m[3]))
 best=-INF;bmv=ms[0][1];a0=a
 for i,(nb,path,isc,sc)in enumerate(ms):
  nc2=0 if isc else nc+1
  if d>1 and i>=2 and not isc:
   v=-search(nb,1-s,nc2,d-2,-b,-a,p+1)
   if v>a:v=-search(nb,1-s,nc2,d-1,-b,-a,p+1)
  else:v=-search(nb,1-s,nc2,d-1,-b,-a,p+1)
  if v>best:best=v;bmv=path
  if v>a:a=v
  if a>=b:break
 TT[(bd,s)]=(d,best,0 if a0<best<b else(2 if best<=a0 else 1),bmv)
 return best
def choose(bd,s,nc):
 ms=gen(bd,s)
 if len(ms)==1:return ms[0],0
 budget=8000 if sum(map(int.bit_count,bd))<=8 else 3000
 LIM[0]=budget*3;TT.clear();best=ms[0];bv=-INF
 for d in range(1,60):
  N[0]=0;cur=None;cv=-INF
  for nb,path,isc,sc in sorted(ms,key=lambda m:m[1]!=best[1]):
   v=-search(nb,1-s,0 if isc else nc+1,d-1,-INF,INF,1)
   if v>cv:cv=v;cur=(nb,path,isc,sc)
   if N[0]>budget:break
  if cur and(N[0]<=budget or d==1):best,bv=cur,cv
  if N[0]>budget:break
 return best,bv
E=os.environ['MAKEFUN_ENV_URL']
def post(p,b):
 q=R.Request(E+p,data=json.dumps(b).encode())
 try:
  with R.urlopen(q)as r:return json.load(r)
 except:return None
while True:
 g=post('/game',{})
 if not g or g['status']=='done':break
 while g['status']=='your_move':
  t=g['position'].split();bd=[0,0,0,0]
  for i,c in enumerate(t[0]):
   if c!='.':bd['bBwW'.index(c)]|=1<<i
  mv,v=choose(tuple(bd),0 if t[1]=='b'else 1,int(t[2]));p=mv[1]
  if p not in g['legal_moves']:p=g['legal_moves'][0]
  if v<=-700:post('/resign',{'game':g['game']});break
  g=post('/move',{'game':g['game'],'move':p})or post('/move',{'game':g['game'],'move':g['legal_moves'][0]})or exit()
