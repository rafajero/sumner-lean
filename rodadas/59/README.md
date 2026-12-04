# Rodada 59 · Folhas crescendo simultaneamente em dois pivôs

Em 28 escolhas de um par de pivôs de 26 árvores rotuladas do catálogo de Mat, podem-se acrescentar simultaneamente $r$ predecessores de uma fonte $p$ e $s$ sucessores de um sumidouro $q$. Para quaisquer $r,s\ge0$, todo torneio de ordem pelo menos $30+2r+2s$ contém a árvore resultante. Uma aplicação é `c16-224619413`, com folhas apontando para 1 e saindo de 0. O enunciado permite que os dois números cresçam sem limite e independentemente. [Pares e constantes](pairs.csv) · [Teorema all_pairs](Sumner_CatalogPairs.lean)

A rodada 55 tratava um par específico e precisava de uma divisão numérica adaptada àquela árvore. O novo lema recebe as cotas dos dois eixos e as cotas das duas florestas que conservam as folhas do outro pivô. Se uma das ordens de inserção cabe no torneio, a imersão segue. Ao apagar $p$, primeiro se imerge a componente que ainda contém $q$, com suas $s$ folhas, e depois as outras componentes. Isso produz uma cota da forma $\max(A+2s,C+s)$. O procedimento simétrico ao apagar $q$ fornece a segunda escolha. O certificado aritmético cobre todo o quadrante, inclusive os dois eixos. [Critério two_pivots e lema surviving_component](Sumner_TwoPivotCriterion.lean) · [Família anterior](../55/README.md)

O impacto é obter um critério reaplicável e 28 aplicações bivariadas. O número 28 conta pares rotulados testados com sucesso. Uma família pode ter interseção com outra ou com sua dual. As 72 bases de 16 vértices já tinham certificados na rodada 53. O resultado amplia as ordens cobertas para as expansões descritas. O passo seguinte é medir o que se ganha quando os dois limites lineares só se compensam fora de uma faixa finita. [Catálogo de partida](../53/README.md) · [Suplemento de Mat](https://zenodo.org/records/24663659)

Para reproduzir a seleção, execute `python3 make_pairs.py --check`. Para compilar, a partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../59`. [Verificação](verification.log)

**Validação em Lean 4.8.0.** A auditoria de 4 declarações encontrou somente os axiomas padrão na cadeia transitiva. O núcleo revalidou 1.136 declarações acrescentadas sobre os módulos de base já verificados.

Registro no Left to Solve como [nota pública 1294312](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1294311).
