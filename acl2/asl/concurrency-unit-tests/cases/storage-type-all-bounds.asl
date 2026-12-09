func checked(probe: integer, first: integer{0..15}, low: integer{0..15}, high: integer{0..15}) => integer
begin
    let bounded = probe as integer{first, low..high};
    return bounded;
end;

func main() => integer
begin
    return checked(3, 3, 5, 7);
end;
