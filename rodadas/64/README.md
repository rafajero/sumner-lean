# Rodada 64 · Um ramo de dois vértices sem aumentar o torneio

Tome duas folhas distintas $u,v$ que estão do mesmo lado do pivô $p$ e cujas posições podem ser trocadas preservando as setas. Conserve a aresta $pu$, retire a aresta $pv$ e coloque uma aresta entre $u$ e $v$. Em Lean, o resultado vale para as duas orientações da aresta interna. A ordem da árvore e a cota de torneio certificada para a configuração inicial são preservadas. Ele também vale depois de acrescentar $r$ e $t$ folhas independentes nas duas direções do pivô. [Teoremas orient_twins, growth e labelled](Sumner_TwinArm.lean)

A prova usa uma imersão da configuração inicial. Se as imagens de $u$ e $v$ já têm a seta pedida, essa imersão serve. Caso contrário, compomos com a troca dos dois rótulos. A imagem da aresta nova fica na direção desejada e a troca preserva todas as setas antigas requeridas. O argumento usa a simetria das duas folhas, sem hipótese sobre a forma do ramo do lado oposto.

Para cada um dos 121 pivôs em 95 árvores da rodada 62, verificamos no grafo rotulado as três folhas, a incidência de cada uma e a ação da transposição sobre todas as setas. O catálogo quantifica sobre qualquer par ordenado de folhas distintas e as duas orientações internas. Reconstruímos as 1.452 escolhas rotuladas nas bases de ordem 16. Cada transformação conserva 15 arestas e deixa componentes de ordens 1, 2 e 12 ao retirar o pivô. Todas as 121 famílias obtidas satisfazem $2n-2$ para $n=16+r+t$ e para todos os naturais $r,t$. Para os mesmos 70 pivôs vale $2n-3$ uniformemente. A cota pontual mais fina do catálogo original também é preservada. [Catálogo e teoremas](Sumner_TwinSites.lean) · [Folhas e transposições verificadas](Sumner_TwinLeaves.lean) · [Cotas de partida](../62/sites.csv)

A transformação deixa um lado com um ramo de dois vértices e $1+r$ folhas. O outro lado contém o ramo original de doze vértices e $t$ folhas. Tomando $r=2$ podemos manter três folhas simples ao lado do novo ramo. Na base $r=t=0$, agrupamos as 1.452 escolhas por isomorfismo e inversão global das setas. Restaram 204 formas distintas, todas diferentes das 95 árvores de partida. Dessas 204, 122 admitem pelo menos uma escolha com a cota uniforme $2n-3$. O script de reprodução confere essas contagens finitas. A conjectura para todas as árvores continua em aberto.

Um próximo caso é a bifurcação com duas setas saindo do centro ou chegando nele. Em um triângulo dirigido cada vértice tem apenas um sucessor e um predecessor. Com quatro folhas intercambiáveis, o grau médio entre as quatro imagens é $3/2$. Há um vértice com dois sucessores e outro com dois predecessores. Isso sugere como tratar $r\ge1$ e isola o caso de apenas três folhas.

**Reprodução.** Execute `python3 make_arms.py` nesta pasta para reproduzir todas as escolhas de folhas. A partir de `rodadas/09`, execute `lake env python3 ../34/verify.py ../64 --cached` com o toolchain do projeto. A prova reutiliza a extensão em duas direções da rodada 61, a transposição de uma equivalência da Mathlib e o catálogo da rodada 62. [Auditoria](Sumner_Audit64.lean) · [Rodada 61](../61/Sumner_PendantLabels.lean) · [Enunciado-alvo](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

## Validação e registro

Compilamos os módulos desta rodada com Lean 4.8.0. A auditoria de 7 declarações encontrou apenas axiomas padrão do Lean. Uma segunda verificação pelo núcleo revalidou 147 declarações nos módulos indicados no registro, sobre suas importações diretas. [Relatório e lista de axiomas](verification.log)

Publicamos a [nota 1357552 no Left to Solve](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1357551). A submissão oficial da conjectura completa permanece em aberto.
