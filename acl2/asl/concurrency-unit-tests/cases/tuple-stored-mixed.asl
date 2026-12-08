func stored(x: integer, bits_in: bits(3)) => (integer, bits(3), boolean)
begin
    let saved = (x, bits_in, TRUE);
    return saved;
end;

func main() => integer
begin
    let x = 1;
    let word = '001';
    var result: integer;
    (result, -, -) = stored(x, word);
    return result;
end;
