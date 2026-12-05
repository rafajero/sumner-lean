# Rodada 84 · Uma família de Sumner com dois números independentes de folhas

O alvo geral é imergir toda árvore orientada de ordem $n\ge2$ em cada torneio com pelo menos $2n-2$ vértices. Esta rodada resolve o próximo caso da [rodada 83](../83/README.md) e dá uma extensão com dois parâmetros. A [H3 residual](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) continua aberta.

## Resultados

Partimos da árvore de 17 vértices da R82. A espinha é $0\leftarrow1\leftarrow2\to3\to4\leftarrow5\leftarrow6\to7\to8$. Há ainda as arestas $0\to9$, $0\to10$, $11\to0$, $12\to2$, $13\to6$, $8\to14$, $8\to15$ e $16\to8$. Acrescentamos $r$ folhas que apontam para 0 e $s$ folhas para as quais 8 aponta. Chamamos a árvore resultante de $T_{r,s}$.

| Árvore | Ordem da árvore | Ordem suficiente de qualquer torneio |
|---|---:|---:|
| $T_{t,t}$, todo $t\ge0$ | $17+2t$ | $28+4t=2n-6$ |
| $T_{r,s}$, quaisquer $r,s\ge0$ | $17+r+s$ | $32+2r+2s=2n-2$ |

As cotas são suficientes. Para $t=0$ a R83 já dava 26. O teorema diagonal usa o predicado rotulado original `Family83.tree`, inclusive a numeração intercalada das folhas. O teorema de dois parâmetros usa 14 rótulos fixos, um grupo de $r+1$ folhas entrando em 0 e outro de $s+2$ saindo de 8. [Teorema diagonal](Sumner_Universal84.lean) · [Teorema com dois parâmetros](Sumner_Independent84.lean)

## Como os pivôs fecham a diagonal

Para $t\ge2$, tomamos um torneio de ordem $M=28+4t$. Basta considerar essa ordem, pois qualquer torneio maior contém um subtorneio de ordem $M$. Se uma posição tem grau de saída $z$, seu grau de entrada é $M-1-z$. Para cada pivô basta que esses dois graus comportem os ramos correspondentes. A tabela dá intervalos suficientes.

| Pivô da árvore | Graus de saída utilizáveis |
|---|---|
| 0 | $2\le z<2t+5$ |
| 1 | $2t+5\le z<2t+12$ |
| 3 | $2t+12\le z\le 2t+16$ |

O lema de graus garante uma posição com pelo menos dois sucessores e pelo menos $2t+11$ predecessores. Seu grau de saída está na união da tabela. Para $t=1$, dois pivôs dão uma prova específica na ordem 32. Para $t=0$, aplica-se a cota 26. [Orçamentos dos ramos](Sumner_ArmBudgets84.lean) · [Rótulos e pivôs](Sumner_FamilyPivots84.lean)

## Por que as duas quantidades podem variar livremente

Quando $|r-s|\le2$, completamos ambos os grupos até $\max(r,s)$ e usamos a folga de quatro vértices da diagonal. Os casos de parâmetros menores que dois também estão verificados. Se predominam as folhas de entrada, a janela de graus trata a diferença três. Para diferenças maiores, basta o pivô 0 com os ramos e as folhas entrando na mesma vizinhança.

No outro sentido, removemos todas as $s+2$ folhas de saída de 8. A árvore podada entra em qualquer torneio de ordem $2r+26$. Remover também 8 deixa um vértice isolado, antes ligado a ele. A floresta resultante cabe em $2r+20$. Para provar as duas cotas, usamos 0 quando há sucessores suficientes. Caso contrário, o vértice 4 recebe suas duas arestas da espinha e os ramos cabem na vizinhança de entrada. Ao recolocar as folhas de 8, as imagens de 7, de 16 e do próprio 8 não ocupam vagas de saída. Essas três posições dão a desigualdade necessária já para $s\ge r+2$. [Prova da poda e da recolocação](Sumner_Independent84.lean) · [Lema de transferência reutilizado](../55/Sumner_PureLeafTransfer.lean)

## Verificação e alcance

Os quatro módulos da rodada foram compilados com o Lean 4.8.0 do repositório. A auditoria consulta `#print axioms` para 20 declarações, incluindo os dois teoremas finais. O kernel revalidou 865 declarações. As únicas dependências axiomáticas dos teoremas auditados foram `propext`, `Quot.sound` e `Classical.choice`. Os resultados estão no [registro de verificação](verification.log). [Auditoria](Sumner_Audit84.lean) · [Revalidação](Sumner_Replay84.lean)

Consultamos a H3, a [H2 aceita](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H2), os lemas de pivôs, graus e transferência do repositório, e as ferramentas de imersão e cardinalidade da Mathlib. A prova assintótica de Kühn, Mycroft e Osthus resolve a conjectura geral para ordens suficientemente grandes. Aqui a cota explícita para esta orientação vale desde $r=s=0$. [Kühn, Mycroft e Osthus](https://doi.org/10.1112/plms/pdq035) · [Dross e Havet](https://doi.org/10.1016/j.jctb.2021.06.003)

A dependência estrutural mais clara é o uso de 4 como sumidouro após a poda. O próximo teste é inverter apenas $3\to4$ e verificar se outro pivô cobre os graus de saída 0, 1 e 2. Isso testa se o argumento se transfere para outra orientação da espinha de nove vértices.
