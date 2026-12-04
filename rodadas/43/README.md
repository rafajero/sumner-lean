# Rodada 43 · Quatro grupos de folhas na espinha alternada

Na espinha $u\to v\leftarrow w\to z$, sejam $a$ folhas apontando para $u$, $p$ para $v$, $q$ recebendo de $w$ e $b$ recebendo de $z$. Para quaisquer $a,p,q,b\ge0$, a árvore de ordem $n=a+p+q+b+4$ se imerge em todo torneio com pelo menos $2n-2$ vértices. Os quatro grupos podem ser vazios. [Teorema e aplicação](Sumner_FourGroups.lean) · [Definição das arestas](Sumner_FourWings.lean)

## Prova

Ponha $k=n-2$. Em ao menos $2k+2$ vértices, escolha um vértice com ao menos $k+1$ predecessores. No torneio sem ele, escolha outro com ao menos $k$ predecessores. Excluídas as duas pontas, cada uma continua tendo pelo menos $k$ predecessores. A própria aresta do torneio dá a ordem $x\to y$ em que se colocam $u,v$.

Suponha $a+p\ge b+q$. No conjunto dos predecessores de $y$, excluindo $x$, coloque a arborescência enraizada em $w$ com $b+q+2$ vértices. A cota formalizada de Dross e Havet é a ordem mais o número de folhas terminais menos um. A raiz tem um filho, portanto a cota é no máximo $2(b+q+1)\le k$. Foram ocupados apenas $b+q+2$ lugares. Cada uma das duas pontas ainda dispõe de pelo menos $k-(b+q+2)=a+p$ predecessores externos. Escolha $a$ para $u$ e depois $p$ para $v$, evitando os escolhidos. Para $b+q>a+p$, inverta o torneio e troque as duas metades. Isso também cobre empates e zeros. [Dross e Havet](https://doi.org/10.1016/j.jctb.2021.06.003)

A equivalência `previousLabels` e o lema `previous_edges` identificam exatamente a relação da rodada 42 com $p=q=1$. Foram consultados a família anterior no repositório, o argumento das florestas adiadas de Mat e as referências sobre lagartas de espinha dirigida ou diâmetro até quatro. A prioridade bibliográfica desta família específica permanece indeterminada. [Equivalência em Lean](Sumner_FourLabels.lean) · [Mat, seção 5](https://doi.org/10.5281/zenodo.24663659) · [Casos de Reid e Wormald](https://www.cs.rhul.ac.uk/home/gutin/paperstsp/t1.pdf)

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../43`. Lean 4.8.0, seis relatórios `#print axioms` e 1.721 declarações revalidadas pelo núcleo. Somente `propext`, `Classical.choice` e `Quot.sound`. O objetivo geral para árvores arbitrárias continua em aberto. O censo seguinte testa a ordem 13. [Auditoria](verification.log)

Registro no Left to Solve como [nota pública 1239329](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1239328).
